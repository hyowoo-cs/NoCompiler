//! The proposer (Lean `InferBase.lean` and the per-ISA `infer`): loop candidates, the ordered
//! tries, `endsAlign`, symbolic samples, `invOf`, `candFacts`, Houdini, the first certificate
//! the check accepts.

use super::check::*;
use super::*;
use crate::symbolic::arithmetic::norm::{nf, strip32};

/// A choice of cuts (left and right points) and its loop pairing.
type Choice = (Vec<(u64, u64)>, (usize, usize));

// ------------------------------------------------------------------------------------------
// Loop candidates

/// `reachesIn`: `dst` reachable from `src` by fall-through and branch edges.
fn reaches_in(isa: &dyn Isa, src: u64, dst: u64, npcs: usize) -> bool {
    let mut todo = vec![src];
    let mut seen: Vec<u64> = Vec::new();
    let mut n = 4 * npcs + 4;
    while let Some(p) = todo.first().cloned() {
        if n == 0 {
            return false;
        }
        n -= 1;
        todo.remove(0);
        if p == dst {
            return true;
        }
        if !isa.in_dom(p) || seen.contains(&p) {
            continue;
        }
        let mut succ: Vec<u64> = Vec::new();
        if isa.falls(p) {
            succ.push(isa.next_pc(p));
        }
        succ.extend(isa.target(p));
        succ.extend(todo);
        todo = succ;
        seen.insert(0, p);
    }
    false
}

/// `loopCands`: per loop head (ascending), the head, the block leaders up to its last back
/// edge, then its latches.
pub(crate) fn loop_cands(isa: &dyn Isa) -> Vec<Vec<u64>> {
    let pcs = isa.pcs();
    let leaders = dedup(
        pcs.iter()
            .flat_map(|&pc| match isa.target(pc) {
                Some(t) => vec![t, isa.next_pc(pc)],
                None => vec![],
            })
            .collect(),
    );
    let backs: Vec<(u64, u64)> = pcs
        .iter()
        .filter_map(|&pc| {
            let t = isa.target(pc)?;
            (t <= pc && isa.in_dom(t) && reaches_in(isa, t, pc, pcs.len())).then_some((t, pc))
        })
        .collect();
    let heads = qsort(dedup(backs.iter().map(|b| b.0).collect()), &|a, b| a < b);
    let latched: Vec<(u64, u64)> = backs.iter().map(|&(h, p)| (h, isa.latch(h, p))).collect();
    heads
        .iter()
        .map(|&h| {
            let last = backs
                .iter()
                .filter(|b| b.0 == h)
                .fold(h, |m, b| if m < b.1 { b.1 } else { m });
            let mut pts = vec![h];
            pts.extend(qsort(
                leaders
                    .iter()
                    .copied()
                    .filter(|&l| h < l && l <= last && isa.in_dom(l))
                    .collect(),
                &|a, b| a < b,
            ));
            // `withLatches`
            let ls: Vec<u64> = latched
                .iter()
                .filter(|b| b.0 == h && !pts.contains(&b.1))
                .map(|b| b.1)
                .collect();
            pts.extend(qsort(dedup(ls), &|a, b| a < b));
            pts
        })
        .collect()
}

/// `chooseN`.
fn choose_n<T: Clone>(n: usize, xs: &[T]) -> Vec<Vec<T>> {
    if n == 0 {
        return vec![vec![]];
    }
    match xs.split_first() {
        None => vec![],
        Some((x, rest)) => {
            let mut out: Vec<Vec<T>> = choose_n(n - 1, rest)
                .into_iter()
                .map(|mut v| {
                    v.insert(0, x.clone());
                    v
                })
                .collect();
            out.extend(choose_n(n, rest));
            out
        }
    }
}

/// `loopPairings`.
fn loop_pairings(ll: &[Vec<u64>], lr: &[Vec<u64>]) -> Vec<Vec<(Vec<u64>, Vec<u64>)>> {
    let n = ll.len().min(lr.len());
    if n == 0 {
        return vec![];
    }
    let mut out = Vec::new();
    for a in choose_n(n, ll) {
        for b in choose_n(n, lr) {
            out.push(a.iter().cloned().zip(b.iter().cloned()).collect());
        }
    }
    out.truncate(4);
    out
}

/// `loopRatios`.
pub(crate) const LOOP_RATIOS: [(usize, usize); 11] = [
    (1, 1),
    (2, 1),
    (1, 2),
    (4, 1),
    (1, 4),
    (8, 1),
    (1, 8),
    (3, 1),
    (1, 3),
    (16, 1),
    (1, 16),
];

/// `cutChoices`.
fn cut_choices(cs: &[(Vec<u64>, Vec<u64>)]) -> Vec<Vec<(u64, u64)>> {
    let per: Vec<Vec<(u64, u64)>> = cs
        .iter()
        .map(|(a, b)| {
            let ps: Vec<(u64, u64)> = a
                .iter()
                .flat_map(|&x| b.iter().map(move |&y| (x, y)))
                .collect();
            let idx = |p: &(u64, u64)| {
                a.iter().position(|&x| x == p.0).unwrap_or(a.len())
                    + b.iter().position(|&y| y == p.1).unwrap_or(b.len())
            };
            qsort(ps, &|p, q| idx(p) < idx(q))
        })
        .collect();
    per.iter().rev().fold(vec![vec![]], |acc, opts| {
        let mut out: Vec<Vec<(u64, u64)>> = Vec::new();
        for o in opts {
            for rest in &acc {
                let mut v = vec![*o];
                v.extend(rest.iter().cloned());
                out.push(v);
            }
        }
        out.truncate(32);
        out
    })
}

/// `loopTries`.
pub(crate) fn loop_tries(
    ll: &[Vec<u64>],
    lr: &[Vec<u64>],
    ratios: &[(usize, usize)],
) -> Vec<Choice> {
    let mut out = Vec::new();
    for ps in loop_pairings(ll, lr) {
        let cc = cut_choices(&ps);
        for &r in ratios {
            for c in &cc {
                out.push((c.clone(), r));
            }
        }
    }
    out
}

// ------------------------------------------------------------------------------------------
// Samples and invariants

#[derive(Clone)]
pub(crate) struct Sample {
    pub cut: usize,
    pub l: Side,
    pub r: Side,
    pub p: Path,
}

impl Pair<'_> {
    /// `endsAlign`: the path ends from the entry, and from each first arrival one segment on,
    /// pair up as the checker needs them.
    pub fn ends_align(&self, dec: &Dec, x: &Cert) -> bool {
        let ok = |e: &(Side, Side, Path)| match (e.0.pc, e.1.pc) {
            (None, None) => true,
            (Some(_), Some(_)) => cut_idx(x, &e.0, &e.1).is_some(),
            _ => false,
        };
        let (sl, sr, p, _) = self.starts(x).swap_remove(0);
        match self.seg_ends(dec, x, &sl, &sr, &p, true, true) {
            None => false,
            Some(es) => {
                if std::env::var_os("REL_SEARCH_TRACE").is_some() {
                    for e in &es {
                        eprintln!(
                            "  end {:?} {:?} {}",
                            e.0.pc.map(|v| format!("{v:#x}")),
                            e.1.pc.map(|v| format!("{v:#x}")),
                            e.2.iter()
                                .map(|q| format!("{}={}", tm_lean(&q.0), q.1))
                                .collect::<Vec<_>>()
                                .join(" ")
                        );
                    }
                }
                es.iter().all(ok)
                    && es.iter().all(|e| match e.0.pc {
                        None => true,
                        Some(_) => self
                            .seg_ends(dec, x, &e.0, &e.1, &e.2, true, true)
                            .is_some_and(|v| v.iter().all(ok)),
                    })
            }
        }
    }

    /// `samples`: the first arrivals, then `rounds` more iterations (at most `cap`).
    pub fn samples(&self, dec: &Dec, x: &Cert, rounds: usize, cap: usize) -> Vec<Sample> {
        let to_s = |e: (Side, Side, Path)| {
            cut_idx(x, &e.0, &e.1).map(|i| Sample {
                cut: i,
                l: e.0,
                r: e.1,
                p: e.2,
            })
        };
        let (sl, sr, p, _) = self.starts(x).swap_remove(0);
        let first: Vec<Sample> = self
            .seg_ends(dec, x, &sl, &sr, &p, true, true)
            .unwrap_or_default()
            .into_iter()
            .filter_map(to_s)
            .collect();
        let mut all: Vec<Sample> = first.clone();
        let mut front = first;
        for _ in 0..rounds {
            let next: Vec<Sample> = front
                .iter()
                .flat_map(|s| {
                    self.seg_ends(dec, x, &s.l, &s.r, &s.p, true, true)
                        .unwrap_or_default()
                })
                .filter_map(to_s)
                .collect();
            all.extend(next.iter().cloned());
            front = next;
            if all.len() >= cap {
                break;
            }
        }
        all.truncate(cap);
        all
    }
}

/// What an invariant talks about on one side: a register or a stack slot.
#[derive(Clone)]
enum Obsv {
    Reg(usize),
    Slot(P, u64),
}

impl PartialEq for Obsv {
    fn eq(&self, o: &Obsv) -> bool {
        match (self, o) {
            (Obsv::Reg(a), Obsv::Reg(b)) => a == b,
            (Obsv::Slot(a, w), Obsv::Slot(b, v)) => Rc::ptr_eq(a, b) && w == v,
            _ => false,
        }
    }
}

fn obs_value(dec: &Dec, p: &Path, s: &Side, o: &Obsv) -> P {
    match o {
        Obsv::Reg(r) => norm(&simp_p(dec, p, &s.get(*r))),
        Obsv::Slot(a, w) => norm(&simp_p(dec, p, &nf(&ld(ld_of_width(*w), &s.mem, a)))),
    }
}

/// `slotsOf`: the stack slots stored to in the zone.
fn slots_of(sp: usize, zone: u64, ms: &[P], lw: bool) -> Vec<(P, u64)> {
    let mut out: Vec<(P, u64)> = Vec::new();
    for m in ms {
        for (a, w) in stores(m) {
            let a = norm(&a);
            if zone > 0
                && in_zone(sp, zone, &if lw { strip_mask32(&a) } else { a.clone() }, w)
                && !out.iter().any(|q| Rc::ptr_eq(&q.0, &a) && q.1 == w)
            {
                out.push((a, w));
            }
        }
    }
    out
}

/// `stripMask32`: an outer 32-bit mask dropped (Thumb-2 stack addresses).
fn strip_mask32(a: &P) -> P {
    match &**a {
        Tm::Rop(ROp::And, x, m) | Tm::Rop(ROp::And, m, x) if m.as_lit() == Some(0xffff_ffff) => {
            x.clone()
        }
        _ => a.clone(),
    }
}

/// `lowMask`: a 32-bit value from a relation over low words (a variable stays as it is).
fn low_mask(t: P) -> P {
    match &*t {
        Tm::Var(_) => t,
        _ => rop(ROp::And, &t, &lit(0xffff_ffff)),
    }
}

/// `affine`: `target k = D + Σ c_q · basis_q k` for every sample.
fn affine(basis: &[Vec<LinW>], target: &[LinW]) -> Option<(Vec<u64>, LinW)> {
    let mut atoms: Vec<P> = Vec::new();
    for l in target.iter().chain(basis.iter().flatten()) {
        for (_, a) in &l.ts {
            atoms.push(a.clone());
        }
    }
    let atoms = dedup_terms(atoms);
    let nslots = atoms.len() + 1;
    let nb = basis.len();
    let n = nb + nslots;
    let zero = LinW::lit(0);
    let mut rows = Vec::new();
    for k in 0..target.len() {
        for j in 0..nslots {
            let a = if j == 0 { None } else { Some(&atoms[j - 1]) };
            let mut row: Vec<u64> = basis
                .iter()
                .map(|b| coeff_of(b.get(k).unwrap_or(&zero), a))
                .collect();
            row.extend((0..nslots).map(|j2| u64::from(j2 == j)));
            row.push(coeff_of(target.get(k).unwrap_or(&zero), a));
            rows.push(row);
        }
    }
    let x = solve_mod(n, rows)?;
    let mut d = LinW::lit(x.get(nb).copied().unwrap_or(0));
    for (j, t) in atoms.iter().enumerate() {
        d = d.add(&LinW::atom(t).smul(x.get(nb + 1 + j).copied().unwrap_or(0)));
    }
    Some((x[..nb].to_vec(), d))
}

/// `combo`.
fn combo(vs: &[u64], cs: &[u64], d: &LinW) -> P {
    vs.iter()
        .zip(cs)
        .fold(d.clone(), |acc, (v, c)| {
            acc.add(&LinW::atom(&var(*v)).smul(*c))
        })
        .to_tm()
}

/// `scaledFact`.
fn scaled_fact(basis: &[Vec<LinW>], vs: &[u64], target: &[LinW], v: u64) -> Option<P> {
    [2u64, 4, 8, 16].iter().find_map(|&k| {
        let t: Vec<LinW> = target.iter().map(|l| l.smul(k)).collect();
        affine(basis, &t).map(|(cs, d)| {
            br(
                BrOp::Beq,
                &rop(ROp::Mul, &lit(k), &var(v)),
                &combo(vs, &cs, &d),
            )
        })
    })
}

/// `prodFact`.
fn prod_fact(ctrs: &[(u64, Vec<LinW>)], args: &[usize], target: &[LinW], v: u64) -> Option<P> {
    ctrs.iter().find_map(|(u, us)| {
        if *u == v {
            return None;
        }
        args.iter().find_map(|&r| {
            let col: Vec<LinW> = us
                .iter()
                .map(|l| l.mul_l(&LinW::atom(&var(r as u64))))
                .collect();
            let (cs, d) = affine(&[us.clone(), col], target)?;
            match cs.as_slice() {
                [c1, c2] if *c2 != 0 => Some(br(
                    BrOp::Beq,
                    &var(v),
                    &LinW::atom(&var(*u))
                        .smul(*c1)
                        .add(&LinW::atom(&rop(ROp::Mul, &var(*u), &var(r as u64))).smul(*c2))
                        .add(&d)
                        .to_tm(),
                )),
                _ => None,
            }
        })
    })
}

/// The invariant at a cut (`invOf`).
pub(crate) struct Inv {
    pub rl: Vec<(usize, P)>,
    pub rr: Vec<(usize, P)>,
    pub sl: Vec<(P, u64, P)>,
    pub sr: Vec<(P, u64, P)>,
    pub vars: Vec<u64>,
    pub base_r: bool,
    pub ints: Vec<u64>,
    pub rels: Vec<P>,
}

pub(crate) fn inv_of(isa: &dyn Isa, dec: &Dec, zone: u64, ss: &[&Sample]) -> Inv {
    let regs = isa.inv_regs();
    let sp = isa.sp();
    let lw = isa.low32();
    let linw = |v: &P| if lw { strip32(&lin(v)) } else { lin(v) };
    let combo = |vs: &[u64], cs: &[u64], d: &LinW| {
        let t = combo(vs, cs, d);
        if lw { low_mask(t) } else { t }
    };
    let st_l = slots_of(
        sp,
        zone,
        &ss.iter().map(|s| s.l.mem.clone()).collect::<Vec<_>>(),
        lw,
    );
    let st_r = slots_of(
        sp,
        zone,
        &ss.iter().map(|s| s.r.mem.clone()).collect::<Vec<_>>(),
        lw,
    );
    let base_r = st_r.is_empty() && !st_l.is_empty();
    let mut slots: Vec<(P, u64)> = st_l.clone();
    for q in &st_r {
        if !slots.iter().any(|x| Rc::ptr_eq(&x.0, &q.0) && x.1 == q.1) {
            slots.push(q.clone());
        }
    }
    let mut obs: Vec<(Obsv, u64, u64)> = regs
        .iter()
        .map(|&r| (Obsv::Reg(r), 32 + r as u64, 64 + r as u64))
        .collect();
    for (i, (a, w)) in slots.iter().enumerate() {
        obs.push((Obsv::Slot(a.clone(), *w), 96 + i as u64, 160 + i as u64));
    }
    let vals_l: Vec<Vec<P>> = obs
        .iter()
        .map(|o| {
            ss.iter()
                .map(|s| obs_value(dec, &s.p, &s.l, &o.0))
                .collect()
        })
        .collect();
    let vals_r: Vec<Vec<P>> = obs
        .iter()
        .map(|o| {
            ss.iter()
                .map(|s| obs_value(dec, &s.p, &s.r, &o.0))
                .collect()
        })
        .collect();
    let needs_w = isa.const_needs_w();
    let constant = |vs: &[P]| -> Option<P> {
        let (v, rest) = vs.split_first()?;
        (rest.iter().all(|x| Rc::ptr_eq(x, v)) && no_hv(v) && (!needs_w || v.is_w()))
            .then(|| v.clone())
    };
    let lins_l: Vec<Vec<LinW>> = vals_l
        .iter()
        .map(|vs| vs.iter().map(linw).collect())
        .collect();
    // indices into `obs`
    let fresh: Vec<usize> = (0..obs.len())
        .filter(|&i| constant(&vals_l[i]).is_none())
        .collect();
    let mut indep: Vec<usize> = fresh.clone();
    let mut deps: Vec<(u64, P)> = Vec::new();
    for &o in &fresh {
        let others: Vec<usize> = {
            let mut v = indep.clone();
            if let Some(p) = v.iter().position(|&x| x == o) {
                v.remove(p);
            }
            v
        };
        let basis: Vec<Vec<LinW>> = others.iter().map(|&i| lins_l[i].clone()).collect();
        if let Some((cs, d)) = affine(&basis, &lins_l[o]) {
            let vs: Vec<u64> = others.iter().map(|&i| obs[i].1).collect();
            deps.push((obs[o].1, combo(&vs, &cs, &d)));
            indep = others;
        }
    }
    let ivars: Vec<u64> = indep.iter().map(|&i| obs[i].1).collect();
    let basis: Vec<Vec<LinW>> = indep.iter().map(|&i| lins_l[i].clone()).collect();
    deps = deps
        .into_iter()
        .map(|(v, e)| match fresh.iter().find(|&&i| obs[i].1 == v) {
            Some(&o) => match affine(&basis, &lins_l[o]) {
                Some((cs, d)) => (v, combo(&ivars, &cs, &d)),
                None => (v, e),
            },
            None => (v, e),
        })
        .collect();
    let expr_l = |i: usize| -> P {
        match constant(&vals_l[i]) {
            Some(v) => v,
            None => match deps.iter().find(|d| d.0 == obs[i].1) {
                Some((_, e)) => e.clone(),
                None => var(obs[i].1),
            },
        }
    };
    let mut vars = ivars.clone();
    let mut exprs_r: Vec<P> = Vec::new();
    let mut rels: Vec<P> = Vec::new();
    let mut rints: Vec<u64> = Vec::new();
    let ctrs_all: Vec<(u64, Vec<LinW>)> = indep
        .iter()
        .map(|&i| (obs[i].1, lins_l[i].clone()))
        .collect();
    let args = isa.arg_regs();
    for i in 0..obs.len() {
        let vs = &vals_r[i];
        match constant(vs) {
            Some(v) => exprs_r.push(v),
            None => {
                let tl: Vec<LinW> = vs.iter().map(linw).collect();
                match affine(&basis, &tl) {
                    Some((cs, d)) => exprs_r.push(combo(&ivars, &cs, &d)),
                    None if lw => {
                        exprs_r.push(var(obs[i].2));
                        vars.push(obs[i].2);
                    }
                    None => {
                        exprs_r.push(var(obs[i].2));
                        vars.push(obs[i].2);
                        match scaled_fact(&basis, &ivars, &tl, obs[i].2) {
                            Some(f) => {
                                rels.push(f);
                                rints.push(obs[i].2);
                            }
                            None => {
                                if let Some(f) = prod_fact(&ctrs_all, &args, &tl, obs[i].2) {
                                    rels.push(f);
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    let mut rl = Vec::new();
    let mut rr = Vec::new();
    let mut sl = Vec::new();
    let mut sr = Vec::new();
    for (i, o) in obs.iter().enumerate() {
        match &o.0 {
            Obsv::Reg(r) => {
                rl.push((*r, expr_l(i)));
                rr.push((*r, exprs_r[i].clone()));
            }
            Obsv::Slot(a, w) => {
                if !st_l.is_empty() {
                    sl.push((a.clone(), *w, expr_l(i)));
                }
                if !st_r.is_empty() {
                    sr.push((a.clone(), *w, exprs_r[i].clone()));
                }
            }
        }
    }
    let counter = |vs: &[P]| {
        vs.iter().all(|v| {
            lin(v)
                .ts
                .iter()
                .all(|(_, a)| matches!(&**a, Tm::Var(i) if *i < if lw { 15 } else { 32 }))
        })
    };
    let cidx: Vec<usize> = indep
        .iter()
        .copied()
        .filter(|&i| counter(&vals_l[i]))
        .collect();
    let mut ints: Vec<u64> = cidx.iter().map(|&i| obs[i].1).collect();
    let ctrs: Vec<(u64, Vec<LinW>)> = cidx
        .iter()
        .map(|&i| (obs[i].1, lins_l[i].clone()))
        .collect();
    let prods: Vec<P> = indep
        .iter()
        .filter(|_| !lw)
        .filter_map(|&i| prod_fact(&ctrs, &args, &lins_l[i], obs[i].1))
        .collect();
    ints.extend(rints);
    rels.extend(prods);
    Inv {
        rl,
        rr,
        sl,
        sr,
        vars,
        base_r,
        ints,
        rels,
    }
}

/// `opsT`.
fn ops_t(t: &P) -> Vec<P> {
    match &**t {
        Tm::Br(_, x, y) => vec![x.clone(), y.clone()],
        Tm::Ite(c, a, d) if matches!(&**a, Tm::Blit(true)) => {
            let mut v = ops_t(c);
            v.extend(ops_t(d));
            v
        }
        Tm::Bnot(c) => ops_t(c),
        _ => vec![],
    }
}

/// `entryVars`.
fn entry_vars(isa: &dyn Isa, ts: &[P]) -> Vec<P> {
    let mut out: Vec<P> = Vec::new();
    for t in ts {
        for (_, a) in lin(t).ts {
            out.push(a);
        }
        out.push(t.clone());
    }
    dedup_terms(
        out.into_iter()
            .filter(|t| matches!(&**t, Tm::Var(i) if isa.entry_var(*i)))
            .collect(),
    )
}

/// `candFacts`.
fn cand_facts(isa: &dyn Isa, vars: &[u64], pre: &[P], inv: &[P]) -> Vec<P> {
    let mut src: Vec<P> = inv.to_vec();
    for f in pre {
        src.extend(ops_t(&lit_of(&norm(f)).0));
    }
    let args = entry_vars(isa, &src);
    let vs: Vec<P> = vars.iter().map(|&v| var(v)).collect();
    let mut others = vs.clone();
    others.extend(args);
    let others = dedup_terms(others);
    let mut out: Vec<P> = pre.to_vec();
    for x in &vs {
        out.push(bnot(&br(BrOp::Beq, x, &lit(0))));
    }
    for x in &vs {
        for y in &others {
            if !Rc::ptr_eq(x, y) {
                out.push(bnot(&br(BrOp::Bltu, y, x)));
            }
        }
    }
    if isa.signed_facts() {
        for x in &vs {
            out.push(bnot(&br(BrOp::Blt, x, &lit(0))));
        }
        for x in &vs {
            for y in &others {
                if !Rc::ptr_eq(x, y) {
                    out.push(br(BrOp::Blt, x, y));
                }
            }
        }
    }
    out
}

// ------------------------------------------------------------------------------------------
// Houdini and the search

impl Pair<'_> {
    /// One Houdini round: drop the facts some arrival does not establish.
    fn houdini1(&self, dec: &Dec, x: &Cert) -> Cert {
        let mut arr: Vec<(usize, Side, Side, Path)> = Vec::new();
        for (sl, sr, p, _) in self.starts(x) {
            for (a, b, q) in self
                .seg_ends(dec, x, &sl, &sr, &p, true, true)
                .unwrap_or_default()
            {
                if let Some(i) = cut_idx(x, &a, &b) {
                    arr.push((i, a, b, q));
                }
            }
        }
        let mut y = x.clone();
        for (i, c) in y.cuts.iter_mut().enumerate() {
            let here: Vec<&(usize, Side, Side, Path)> = arr.iter().filter(|a| a.0 == i).collect();
            let pins: Vec<HashMap<u64, P>> = here.iter().map(|a| pin(c, &a.1, &a.2)).collect();
            let keep: Vec<P> = c
                .facts
                .iter()
                .filter(|f| {
                    here.iter().zip(&pins).all(|(a, th)| {
                        let thf = |v: u64| th.get(&v).cloned();
                        let mu = |j: u64| memories(c, &a.1, &a.2, j);
                        let g = norm(&subst(&thf, &mu, f));
                        let r = dec.dec(&a.3, &g);
                        if r != Some(true) && std::env::var_os("REL_SEARCH_FACTS").is_some() {
                            eprintln!(
                                "  drop {} at {:?}~{:?}: {} -> {r:?}; path {}",
                                tm_lean(f),
                                a.1.pc.map(|v| format!("{v:#x}")),
                                a.2.pc.map(|v| format!("{v:#x}")),
                                tm_lean(&g),
                                a.3.iter()
                                    .map(|q| format!("{}={}", tm_lean(&q.0), q.1))
                                    .collect::<Vec<_>>()
                                    .join(" ")
                            );
                        }
                        r == Some(true)
                    })
                })
                .cloned()
                .collect();
            c.facts = keep;
        }
        y
    }

    /// `houdini`.
    pub fn houdini(&self, dec: &Dec, x: &Cert, rounds: usize) -> Cert {
        let mut x = x.clone();
        for _ in 0..rounds {
            if x.cuts.iter().all(|c| c.facts.is_empty()) {
                return x;
            }
            let y = self.houdini1(dec, &x);
            let same = y
                .cuts
                .iter()
                .zip(&x.cuts)
                .all(|(a, b)| a.facts.len() == b.facts.len());
            x = y;
            if same {
                return x;
            }
        }
        x
    }

    /// `minimize`: drop invariant entries and facts the check does not need (greedy).
    pub fn minimize(&self, dec: &Dec, x: &Cert) -> Cert {
        let prune = |c: &mut Cut| {
            let used = |v: u64| {
                let vt = var(v);
                c.regs_l
                    .iter()
                    .chain(&c.regs_r)
                    .any(|q| Rc::ptr_eq(&q.1, &vt))
                    || c.slots_l
                        .iter()
                        .chain(&c.slots_r)
                        .any(|q| Rc::ptr_eq(&q.2, &vt))
            };
            c.vars = c.vars.iter().copied().filter(|&v| used(v)).collect();
        };
        let mut y = x.clone();
        for i in 0..y.cuts.len() {
            macro_rules! try_drop {
                ($field:ident, $prune:expr) => {
                    let items = y.cuts[i].$field.clone();
                    for k in (0..items.len()).rev() {
                        let mut z = y.clone();
                        let c = &mut z.cuts[i];
                        if let Some(p) = c.$field.iter().position(|q| q == &items[k]) {
                            c.$field.remove(p);
                        } else {
                            continue;
                        }
                        if $prune {
                            prune(c);
                        }
                        if self.check(dec, &z) {
                            y = z;
                        }
                    }
                };
            }
            try_drop!(regs_r, true);
            try_drop!(slots_r, true);
            try_drop!(slots_l, true);
            try_drop!(regs_l, true);
            try_drop!(facts, false);
        }
        let pre = y.pre.clone();
        for k in (0..pre.len()).rev() {
            let mut z = y.clone();
            if let Some(p) = z.pre.iter().position(|q| Rc::ptr_eq(q, &pre[k])) {
                z.pre.remove(p);
                if self.check(dec, &z) {
                    y = z;
                }
            }
        }
        y
    }

    /// The invariants of the cuts of `x0` from samples, the facts that are not inductive dropped.
    pub fn propose(&self, dec: &Dec, x0: &Cert, extra_facts: &[P]) -> Cert {
        let ss = self.samples(dec, x0, 3, 24);
        let mut x = x0.clone();
        for (i, c) in x.cuts.iter_mut().enumerate() {
            let mine: Vec<&Sample> = ss.iter().filter(|s| s.cut == i).collect();
            let inv = inv_of(self.l, dec, x0.zone, &mine);
            let mut invt: Vec<P> = inv
                .rl
                .iter()
                .chain(&inv.rr)
                .filter(|q| !matches!(&*q.1, Tm::Var(v) if *v == q.0 as u64))
                .map(|q| q.1.clone())
                .collect();
            invt.extend(inv.sl.iter().chain(&inv.sr).map(|q| q.2.clone()));
            let mut facts = extra_facts.to_vec();
            facts.extend(cand_facts(self.l, &inv.ints, &x0.pre, &invt));
            facts.extend(inv.rels);
            c.vars = inv.vars;
            c.regs_l = inv.rl;
            c.regs_r = inv.rr;
            c.slots_l = inv.sl;
            c.slots_r = inv.sr;
            c.base_r = inv.base_r;
            c.facts = facts;
        }
        if std::env::var_os("REL_SEARCH_FACTS").is_some() {
            for c in &x.cuts {
                eprintln!(
                    "  candidates: {}",
                    c.facts.iter().map(tm_lean).collect::<Vec<_>>().join(" ; ")
                );
            }
        }
        self.houdini(dec, &x, 8)
    }
}

/// What the search did, for the report.
#[derive(Default, Debug)]
pub(crate) struct Stats {
    pub tries: usize,
    pub solved: usize,
    pub checks: usize,
}

/// `infer`: the first certificate this module's check accepts (minimised when `min`), and the
/// last one tried otherwise.
pub(crate) fn infer(
    pair: &Pair,
    dec: &Dec,
    outs: Vec<usize>,
    zone: u64,
    pre: Vec<P>,
    min: bool,
    stats: &mut Stats,
) -> (Cert, bool) {
    let ll = loop_cands(pair.l);
    let lr = loop_cands(pair.r);
    let base = Cert::new(outs, zone, pre.clone());
    if ll.is_empty() && lr.is_empty() {
        stats.checks += 1;
        let ok = pair.check(dec, &base);
        return (base, ok);
    }
    let mut last = base.clone();
    for (choice, (kl, kr)) in loop_tries(&ll, &lr, pair.l.ratios()) {
        if stats.solved >= 24 {
            break;
        }
        stats.tries += 1;
        let mut x0 = base.clone();
        x0.cuts = choice
            .iter()
            .enumerate()
            .map(|(i, &(pl, pr))| Cut::new(pl, pr, kl, kr, i as u64 + 1))
            .collect();
        let dbg = std::env::var_os("REL_SEARCH_DEBUG").is_some();
        let t0 = std::time::Instant::now();
        let al = pair.ends_align(dec, &x0);
        if dbg {
            let cs: Vec<String> = choice
                .iter()
                .map(|(a, b)| format!("{a:#x}~{b:#x}"))
                .collect();
            eprintln!(
                "try {}: {} {kl}:{kr} align {al} ({} ms)",
                stats.tries,
                cs.join(","),
                t0.elapsed().as_millis()
            );
        }
        if !al {
            continue;
        }
        stats.solved += 1;
        let t1 = std::time::Instant::now();
        let x2 = pair.propose(dec, &x0, &[]);
        let t2 = std::time::Instant::now();
        stats.checks += 1;
        let ok = pair.check(dec, &x2);
        if dbg {
            eprintln!(
                "  propose {} ms, check {ok} {} ms",
                (t2 - t1).as_millis(),
                t2.elapsed().as_millis()
            );
            if !ok {
                eprintln!("  why: {:?}", pair.explain(dec, &x2));
                eprintln!("  cert: {}", x2.to_lean());
            }
        }
        if ok {
            if min {
                let x3 = pair.minimize(dec, &x2);
                return (x3, true);
            }
            return (x2, true);
        }
        last = x2;
    }
    (last, false)
}
