//! `reorder … block`s in the search port (Lean `Rel/Reorder/`, `Rel/Checker/Gen/ReorderBlock.lean`),
//! with Rust's decisions (the SMT solvers): the diagnosis of a given certificate's blocks before
//! Lean checks them once. Per side, the unit's exploration from its head and each end's checks
//! (`Spec.check`: the writes, the next visit, the exit, also at the head itself), the per-visit
//! queries (`visitOk`); across the sides, the per-cell comparison (`pairCheck`); at the general
//! checker's cut, the start cut (`Block.entryOk`) and the segment from the exit cut
//! (`Block.exitCut`). Untrusted: Lean's `checkB` is the authority.
//!
//! The per-cell comparison is Lean's: the right unit's loads from its start memory read the left
//! one's where their 8 bytes are outside out ∪ zone, or where they are one-byte loads at the
//! compared cell (`agreeR`); then the two bytes at the cell must be equal.

use super::check::*;
use super::*;
use crate::symbolic::arithmetic::norm::nf;

/// Lean `Reorder.AExp`.
#[derive(Clone, Debug)]
pub(crate) enum AExp {
    Lit(u64),
    Reg(usize),
    Slot(usize, u64),
    Cvar(u64),
    Add(Box<AExp>, Box<AExp>),
    Mul(Box<AExp>, Box<AExp>),
    Rw(RWOp, Box<AExp>, Box<AExp>),
}

impl AExp {
    /// `AExp.toTm σ cvT`.
    pub fn tm(&self, s: &Side, cv: &dyn Fn(u64) -> P) -> P {
        match self {
            AExp::Lit(w) => lit(*w),
            AExp::Reg(r) => s.get(*r),
            AExp::Slot(r, k) => ld(LdOp::Ld, &s.mem, &rop(ROp::Add, &s.get(*r), &lit(*k))),
            AExp::Cvar(v) => cv(*v),
            AExp::Add(a, b) => rop(ROp::Add, &a.tm(s, cv), &b.tm(s, cv)),
            AExp::Mul(a, b) => rop(ROp::Mul, &a.tm(s, cv), &b.tm(s, cv)),
            AExp::Rw(o, a, b) => rwop(*o, &a.tm(s, cv), &b.tm(s, cv)),
        }
    }
}

/// One side of a block (Lean `Reorder.Spec`, the fields the port models).
#[derive(Clone, Debug)]
pub(crate) struct Spec {
    /// the head cut (one state: its left half)
    pub c: Cut,
    pub exit: u64,
    pub rank: AExp,
    pub n: AExp,
    pub cells: Vec<AExp>,
    pub zone: u64,
    pub zone_hi: u64,
    pub wzone: Option<(u64, u64)>,
    pub fuel: usize,
    pub exitc: Option<Cut>,
}

/// Lean `Reorder.Block` (no preludes, no links).
#[derive(Clone, Debug)]
pub(crate) struct Block {
    pub l: Spec,
    pub r: Spec,
    pub out: P,
    pub len: P,
    pub bind: Vec<(u64, P)>,
    pub keep_l: Vec<(P, P)>,
    pub keep_r: Vec<(P, P)>,
    pub off: u64,
    pub off_xl: u64,
    pub off_xr: u64,
    pub m_x: u64,
}

/// Lean `blockVar`.
const BLOCK_VAR: u64 = 2097152;
/// The second visit's and the right side's variables in the Rust queries (any fresh range).
const SHIFT2: u64 = 1 << 40;
const SHIFT_R: u64 = 1 << 41;
/// The right start memory in the joint valuation (apart from the left one).
const R_MEM: u64 = 1 << 20;

/// Lean `agreeR`: loads from memory `mr` that `ok` admits read memory `ml`.
fn agree(t: &P, mr: u64, ml: u64, ok: &mut dyn FnMut(LdOp, &P) -> bool) -> P {
    let mut f = |u: &P| -> Option<P> {
        match &**u {
            Tm::Ld(o, m, a) if matches!(&**m, Tm::Mvar(j) if *j == mr) => {
                let a2 = agree(a, mr, ml, ok);
                Some(if ok(*o, &a2) {
                    ld(*o, &mvar(ml), &a2)
                } else {
                    ld(*o, m, &a2)
                })
            }
            _ => None,
        }
    };
    ren_mut(&mut f, t)
}

/// `ren` with a stateful renaming.
fn ren_mut(f: &mut dyn FnMut(&P) -> Option<P>, t: &P) -> P {
    if let Some(u) = f(t) {
        return u;
    }
    let mut g = |x: &P| ren_mut(f, x);
    match &**t {
        Tm::Rop(o, a, b) => {
            let (a, b) = (g(a), g(b));
            rop(*o, &a, &b)
        }
        Tm::Rwop(o, a, b) => {
            let (a, b) = (g(a), g(b));
            rwop(*o, &a, &b)
        }
        Tm::Br(o, a, b) => {
            let (a, b) = (g(a), g(b));
            br(*o, &a, &b)
        }
        Tm::Uop(o, a) => mk(Tm::Uop(*o, g(a))),
        Tm::Sh(o, a, n) => sh(*o, &g(a), *n),
        Tm::Shw(o, a, n) => mk(Tm::Shw(*o, g(a), *n)),
        Tm::Ld(o, m, a) => {
            let (m, a) = (g(m), g(a));
            ld(*o, &m, &a)
        }
        Tm::B2w(c) => b2w(&g(c)),
        Tm::Bnot(c) => bnot(&g(c)),
        Tm::Ite(c, a, b) => {
            let (c, a, b) = (g(c), g(a), g(b));
            ite(&c, &a, &b)
        }
        Tm::St(w, m, a, v) => {
            let (m, a, v) = (g(m), g(a), g(v));
            st(*w, &m, &a, &v)
        }
        Tm::Uf(k, a, b, c) => {
            let (a, b, c) = (g(a), g(b), g(c));
            mk(Tm::Uf(*k, a, b, c))
        }
        _ => t.clone(),
    }
}

fn eq_t(a: &P, b: &P) -> P {
    br(BrOp::Beq, a, b)
}
fn ltu(a: &P, b: &P) -> P {
    br(BrOp::Bltu, a, b)
}
fn add1(a: &P, k: u64) -> P {
    rop(ROp::Add, a, &lit(k))
}
fn push(p: &Path, t: P, b: bool) -> Path {
    let mut q = vec![(t, b)];
    q.extend(p.iter().cloned());
    q
}

/// Rename variables and memories of a term.
fn ren(f: &dyn Fn(&P) -> Option<P>, t: &P) -> P {
    if let Some(u) = f(t) {
        return u;
    }
    let g = |x: &P| ren(f, x);
    match &**t {
        Tm::Rop(o, a, b) => rop(*o, &g(a), &g(b)),
        Tm::Rwop(o, a, b) => rwop(*o, &g(a), &g(b)),
        Tm::Br(o, a, b) => br(*o, &g(a), &g(b)),
        Tm::Uop(o, a) => mk(Tm::Uop(*o, g(a))),
        Tm::Sh(o, a, n) => sh(*o, &g(a), *n),
        Tm::Shw(o, a, n) => mk(Tm::Shw(*o, g(a), *n)),
        Tm::Ld(o, m, a) => ld(*o, &g(m), &g(a)),
        Tm::B2w(c) => b2w(&g(c)),
        Tm::Bnot(c) => bnot(&g(c)),
        Tm::Ite(c, a, b) => ite(&g(c), &g(a), &g(b)),
        Tm::St(w, m, a, v) => st(*w, &g(m), &g(a), &g(v)),
        Tm::Uf(k, a, b, c) => mk(Tm::Uf(*k, g(a), g(b), g(c))),
        _ => t.clone(),
    }
}

fn ren_side(f: &dyn Fn(&P) -> Option<P>, s: &Side) -> Side {
    Side {
        pc: s.pc,
        regs: s.regs.iter().map(|t| ren(f, t)).collect(),
        tags: s.tags.clone(),
        mem: ren(f, &s.mem),
    }
}

fn ren_path(f: &dyn Fn(&P) -> Option<P>, p: &Path) -> Path {
    p.iter().map(|q| (ren(f, &q.0), q.1)).collect()
}

impl Spec {
    fn h(&self) -> u64 {
        self.c.pc_l
    }
    fn wz(&self) -> (u64, u64) {
        self.wzone.unwrap_or((self.zone, self.zone_hi))
    }
    /// The head cut as a one-state cut of the checker (both halves the head's).
    fn head_cut(&self) -> Cut {
        let mut c = self.c.clone();
        c.pc_r = c.pc_l;
        c.regs_r = c.regs_l.clone();
        c.slots_r = c.slots_l.clone();
        c
    }
    fn one(c: &Cut) -> Cut {
        let mut c = c.clone();
        c.pc_r = c.pc_l;
        c.regs_r = c.regs_l.clone();
        c.slots_r = c.slots_l.clone();
        c
    }
    /// `Spec.start`.
    pub fn start(&self, n: usize) -> Side {
        cut_side(
            n,
            false,
            Some(self.h()),
            &self.c.regs_l,
            &self.c.slots_l,
            self.c.mem,
        )
    }
    fn p0(&self) -> Path {
        facts_path(&self.c.facts)
    }
    /// `Spec.sT`.
    fn s_t(&self, dec: &Dec, n: usize, e: &AExp) -> P {
        simp_p(dec, &self.p0(), &e.tm(&self.start(n), &var))
    }
    /// The unit's explored ends (`Spec.ends`).
    pub fn ends(
        &self,
        isa: &dyn Isa,
        dec: &Dec,
        exits: &[u64],
    ) -> Result<Vec<(Side, Path)>, String> {
        let k = Cfg {
            isa,
            cuts: vec![(self.h(), 1), (self.exit, 1)],
            exits: exits.to_vec(),
            ro: vec![],
        };
        explore(
            &k,
            dec,
            self.fuel,
            vec![],
            self.start(isa.nslots()),
            self.p0(),
        )
        .ok_or_else(|| format!("the unit's exploration from {:#x} failed", self.h()))
    }

    /// `inZoneH` with the write zone.
    fn in_zone_h(&self, isa: &dyn Isa, a: &P, w: u64) -> bool {
        let (z, zh) = self.wz();
        in_zone(isa.sp(), z, a, w)
            || lin(a)
                .sub(&lin(&var(isa.sp() as u64)))
                .constant()
                .is_some_and(|k| k.wrapping_add(w) <= zh && k <= zh)
    }

    /// One end's checks (`Spec.endOkWith`, no buffers), in words when they fail.
    fn end_ok(&self, isa: &dyn Isa, dec: &Dec, o: &Side, p: &Path) -> Result<(), String> {
        let n = isa.nslots();
        let start = self.start(n);
        let cells: Vec<P> = self.cells.iter().map(|c| self.s_t(dec, n, c)).collect();
        if !Rc::ptr_eq(&mem_base(&o.mem), &mem_base(&start.mem)) {
            return Err("the end's memory is not the start memory plus stores".into());
        }
        for (a, w) in stores(&o.mem) {
            let ok = self.in_zone_h(isa, &a, w)
                || (0..w).all(|i| {
                    cells
                        .iter()
                        .any(|c| dec.dec(p, &eq_t(&add1(&a, i), c)) == Some(true))
                });
            if !ok {
                return Err(format!(
                    "a {w}-byte store at {a:?} outside the zone and the cells"
                ));
            }
        }
        let rank0 = self.s_t(dec, n, &self.rank);
        let n0 = self.s_t(dec, n, &self.n);
        let last = eq_t(&add1(&rank0, 1), &n0);
        match o.pc {
            Some(q) if q == self.h() => {
                if self.exit == self.h() {
                    let p1 = push(&push(p, ltu(&rank0, &n0), true), last.clone(), false);
                    self.next_ok(isa, dec, o, &p1)
                        .map_err(|e| format!("as the next visit (rank + 1 ≠ N): {e}"))?;
                    let p2 = push(p, last, true);
                    self.last_ok(isa, dec, o, &p2)
                        .map_err(|e| format!("as the exit (rank + 1 = N): {e}"))
                } else {
                    self.next_ok(isa, dec, o, p)
                }
            }
            Some(q) if q == self.exit => self.last_ok(isa, dec, o, p),
            q => Err(format!(
                "an end at {:?}, neither the head nor the exit",
                q.map(|v| format!("{v:#x}"))
            )),
        }
    }

    fn next_ok(&self, isa: &dyn Isa, dec: &Dec, o: &Side, p: &Path) -> Result<(), String> {
        let n = isa.nslots();
        let c = self.head_cut();
        if !check_cut(isa, isa, dec, &c, o, o, p) {
            return Err(format!(
                "the head cut: {}",
                cut_why(isa, isa, dec, &c, o, o, p)
            ));
        }
        let th = pin(&c, o, o);
        let cv = |v: u64| th.get(&v).cloned().unwrap_or_else(|| var(v));
        let rank0 = self.s_t(dec, n, &self.rank);
        let n0 = self.s_t(dec, n, &self.n);
        let rank1 = self.rank.tm(o, &cv);
        let n1 = self.n.tm(o, &cv);
        if dec.dec(p, &eq_t(&rank1, &add1(&rank0, 1))) != Some(true) {
            return Err("rank' = rank + 1 not decided".into());
        }
        if dec.dec(p, &ltu(&rank1, &n0)) != Some(true) {
            return Err("rank' < N not decided".into());
        }
        if dec.dec(p, &eq_t(&n1, &n0)) != Some(true) {
            return Err("N' = N not decided".into());
        }
        Ok(())
    }

    fn last_ok(&self, isa: &dyn Isa, dec: &Dec, o: &Side, p: &Path) -> Result<(), String> {
        let n = isa.nslots();
        let rank0 = self.s_t(dec, n, &self.rank);
        let n0 = self.s_t(dec, n, &self.n);
        if dec.dec(p, &eq_t(&add1(&rank0, 1), &n0)) != Some(true) {
            return Err("rank + 1 = N not decided".into());
        }
        if let Some(e) = &self.exitc {
            let c = Self::one(e);
            if !check_cut(isa, isa, dec, &c, o, o, p) {
                return Err(format!(
                    "the exit cut: {}",
                    cut_why(isa, isa, dec, &c, o, o, p)
                ));
            }
        }
        Ok(())
    }

    /// `Spec.check`'s ends and `visitOk`, in words when they fail; the ends when they pass.
    pub fn check(
        &self,
        isa: &dyn Isa,
        dec: &Dec,
        exits: &[u64],
        out: &P,
        len: &P,
    ) -> Result<Vec<(Side, Path)>, String> {
        let ends = self.ends(isa, dec, exits)?;
        for (i, (o, p)) in ends.iter().enumerate() {
            self.end_ok(isa, dec, o, p)
                .map_err(|e| format!("end {i} at {:?}: {e}", o.pc.map(|v| format!("{v:#x}"))))?;
        }
        self.visit_ok(isa, dec, out, len)?;
        Ok(ends)
    }

    /// `visitOk`.
    fn visit_ok(&self, isa: &dyn Isa, dec: &Dec, out: &P, len: &P) -> Result<(), String> {
        let n = isa.nslots();
        let p0 = self.p0();
        let cs: Vec<P> = self.cells.iter().map(|c| self.s_t(dec, n, c)).collect();
        let k = cs.len() as u64;
        if k == 0 {
            return Err("no cells".into());
        }
        for j in 0..cs.len() {
            for i in 0..j {
                if dec.dec(&p0, &eq_t(&cs[i], &cs[j])) != Some(false) {
                    return Err(format!("cells {i} and {j} not proved different"));
                }
            }
        }
        for (i, c) in cs.iter().enumerate() {
            if dec.dec(&p0, &ltu(&rop(ROp::Sub, c, out), len)) != Some(true) {
                return Err(format!("cell {i} not proved inside [out, out + len)"));
            }
        }
        let n0 = self.s_t(dec, n, &self.n);
        if dec.dec(&p0, &eq_t(&rop(ROp::Mul, &n0, &lit(k)), len)) != Some(true) {
            return Err("N · cells = len not decided".into());
        }
        // two visits: the second one's cut variables renamed apart, ranks different
        let vars = self.c.vars.clone();
        let sh2 = move |t: &P| match &**t {
            Tm::Var(v) if vars.contains(v) => Some(var(v + SHIFT2)),
            _ => None,
        };
        let r0 = self.s_t(dec, n, &self.rank);
        let mut p2 = p0.clone();
        p2.extend(ren_path(&sh2, &p0));
        p2.push((eq_t(&r0, &ren(&sh2, &r0)), false));
        for (i, a) in cs.iter().enumerate() {
            for (j, b) in cs.iter().enumerate() {
                if dec.dec(&p2, &eq_t(a, &ren(&sh2, b))) != Some(false) {
                    return Err(format!(
                        "cell {i} of one visit and cell {j} of another (different rank) not proved different"
                    ));
                }
            }
        }
        Ok(())
    }
}

impl Block {
    /// The right side's terms in the joint valuation: its cut variables and havocs apart, its
    /// start memory the left one's.
    fn ren_r(&self) -> impl Fn(&P) -> Option<P> + '_ {
        move |t: &P| match &**t {
            Tm::Var(v) if self.r.c.vars.contains(v) => Some(var(v + SHIFT_R)),
            Tm::Hv(false, r) => Some(hv(true, *r)),
            Tm::Mvar(m) if *m == self.r.c.mem => Some(mvar(R_MEM)),
            _ => None,
        }
    }

    /// `pairCheck`, stated directly (module doc).
    fn pair_check(
        &self,
        isa_l: &dyn Isa,
        isa_r: &dyn Isa,
        dec: &Dec,
        ends_l: &[(Side, Path)],
        ends_r: &[(Side, Path)],
    ) -> Result<(), String> {
        let rr = self.ren_r();
        let (nl, nr) = (isa_l.nslots(), isa_r.nslots());
        let cl: Vec<P> = self
            .l
            .cells
            .iter()
            .map(|c| self.l.s_t(dec, nl, c))
            .collect();
        let cr: Vec<P> = self
            .r
            .cells
            .iter()
            .map(|c| ren(&rr, &self.r.s_t(dec, nr, c)))
            .collect();
        let (z, zh) = (self.l.zone, self.l.zone_hi);
        let in_zone_t = |a: &P| -> P {
            // `zoneR sp z zh`: (a − (sp − z)) < z + zh
            ltu(
                &rop(
                    ROp::Sub,
                    a,
                    &rop(ROp::Sub, &var(isa_l.sp() as u64), &lit(z)),
                ),
                &lit(z + zh),
            )
        };
        let mut f0 = self.l.p0();
        f0.extend(ren_path(&rr, &self.r.p0()));
        for (il, (ol, pl)) in ends_l.iter().enumerate() {
            for (ir, (or, pr)) in ends_r.iter().enumerate() {
                let or = ren_side(&rr, or);
                let mut p = pl.clone();
                p.extend(ren_path(&rr, pr));
                for (a, ta) in cl.iter().enumerate() {
                    for (b, tb) in cr.iter().enumerate() {
                        if dec.dec(&p, &eq_t(ta, tb)) == Some(false) {
                            continue;
                        }
                        let q = push(&p, eq_t(ta, tb), true);
                        let bl = read_byte(dec, &q, &ol.mem, ta);
                        let brr = read_byte(dec, &q, &or.mem, ta);
                        let at =
                            format!("left end {il}, right end {ir}, left cell {a}, right cell {b}");
                        // Lean `agreeR`: the right start memory's loads whose 8 bytes are outside
                        // out ∪ zone, or one-byte loads at the cell, read the left start memory
                        let mut kept = Vec::new();
                        let out8 = |x0: &P| {
                            (0..8u64).all(|i| {
                                let x = add1(x0, i);
                                let inside = ltu(&rop(ROp::Sub, &x, &self.out), &self.len);
                                let on = |q: &Path| {
                                    dec.dec(q, &inside) == Some(false)
                                        && (z + zh == 0
                                            || dec.dec(q, &in_zone_t(&x)) == Some(false))
                                };
                                on(&f0) || on(&q)
                            })
                        };
                        let cell1 = |o: LdOp, x0: &P| {
                            matches!(o, LdOp::Lbu | LdOp::Lb)
                                && dec.dec(&q, &eq_t(x0, ta)) == Some(true)
                                && (z + zh == 0 || dec.dec(&q, &in_zone_t(x0)) == Some(false))
                        };
                        // Lean `canon`: the right byte's loads at an address the path proves equal
                        // to the cell, a load address of the left byte or of the left path
                        let mut cands = vec![ta.clone()];
                        ld_addrs(&bl, &mut cands);
                        for (t, _) in pl.iter() {
                            ld_addrs(t, &mut cands);
                        }
                        let brr = canon(dec, &q, &cands, &brr);
                        let brr = agree(&brr, R_MEM, self.l.c.mem, &mut |o, x0| {
                            let ok = out8(x0) || cell1(o, x0);
                            if !ok {
                                kept.push((o, x0.clone()));
                            }
                            ok
                        });
                        if !(eq_under(dec, 4, &q, &bl, &brr)
                            || dec.dec(&q, &eq_t(&bl, &brr)) == Some(true))
                        {
                            return Err(format!(
                                "{at}: the bytes at the cell are not proved equal\n  left path: {}\n  left: {}\n  right: {}\n  (right start-memory loads kept: {})",
                                pl.iter()
                                    .map(|(t, b)| format!("{b} {}", tm_lean(t)))
                                    .collect::<Vec<_>>()
                                    .join("\n    "),
                                short(&bl),
                                short(&brr),
                                kept.len()
                            ));
                        }
                    }
                }
            }
        }
        Ok(())
    }

    /// `renθ`: block variable `i` (not `ra`) to its term, cut variables of `vs` by `off`.
    fn ren_theta(&self, ra: u64, vs: &[u64], off: u64) -> impl Fn(&P) -> Option<P> + '_ {
        let vs = vs.to_vec();
        move |t: &P| match &**t {
            Tm::Var(i) if *i < 32 && *i != ra => Some(
                self.bind
                    .iter()
                    .find(|b| b.0 == *i)
                    .map(|b| b.1.clone())
                    .unwrap_or_else(|| var(BLOCK_VAR + i)),
            ),
            Tm::Var(i) if vs.contains(i) => Some(var(i + off)),
            _ => None,
        }
    }

    /// `Spec.headC0`'s facts.
    fn head0(s: &Spec, n: usize) -> Vec<P> {
        let st = s.start(n);
        vec![
            eq_t(&s.rank.tm(&st, &var), &lit(0)),
            ltu(&lit(0), &s.n.tm(&st, &var)),
        ]
    }

    /// `Block.entryC`.
    fn entry_cut(&self, ra: u64, nl: usize, nr: usize) -> Cut {
        let tl = self.ren_theta(ra, &self.l.c.vars, 0);
        let tr = self.ren_theta(ra, &self.r.c.vars, self.off);
        let (cl, cr) = (&self.l.c, &self.r.c);
        let mut facts: Vec<P> = cl
            .facts
            .iter()
            .chain(Self::head0(&self.l, nl).iter())
            .map(|f| ren(&tl, f))
            .collect();
        facts.extend(
            cr.facts
                .iter()
                .chain(Self::head0(&self.r, nr).iter())
                .map(|f| ren(&tr, f)),
        );
        // the kept words: their values at the start, outside the out region
        let slots_l: Vec<(P, u64, P)> = cl
            .slots_l
            .iter()
            .map(|s| (ren(&tl, &s.0), s.1, ren(&tl, &s.2)))
            .collect();
        let slots_r: Vec<(P, u64, P)> = cr
            .slots_l
            .iter()
            .map(|s| (ren(&tr, &s.0), s.1, ren(&tr, &s.2)))
            .collect();
        let t0 = self.ren_theta(ra, &[], 0);
        let (out_g, len_g) = (ren(&t0, &self.out), ren(&t0, &self.len));
        let ml = cut_mem(&slots_l, cl.mem);
        let mr = cut_mem(&slots_r, cl.mem);
        for (k, m) in self
            .keep_l
            .iter()
            .map(|k| (k, &ml))
            .chain(self.keep_r.iter().map(|k| (k, &mr)))
        {
            facts.push(eq_t(&ld(LdOp::Ld, m, &k.0), &k.1));
        }
        for k in self.keep_l.iter().chain(self.keep_r.iter()) {
            facts.push(bnot(&ltu(&rop(ROp::Sub, &k.0, &out_g), &len_g)));
            facts.push(bnot(&ltu(&rop(ROp::Sub, &out_g, &k.0), &lit(8))));
        }
        let mut vars: Vec<u64> = cl.vars.clone();
        vars.extend(cr.vars.iter().map(|v| v + self.off));
        vars.extend((0..32u64).filter(|i| *i != ra).map(|i| BLOCK_VAR + i));
        Cut {
            pc_l: cl.pc_l,
            pc_r: cr.pc_l,
            k_l: 1,
            k_r: 1,
            vars,
            mem: cl.mem,
            regs_l: cl.regs_l.iter().map(|q| (q.0, ren(&tl, &q.1))).collect(),
            regs_r: cr.regs_l.iter().map(|q| (q.0, ren(&tr, &q.1))).collect(),
            facts,
            slots_l,
            slots_r,
            base_r: false,
            halves: [vec![], vec![]],
        }
    }

    /// `Block.exitCut` (no zone words: the block's zone must be empty here).
    fn exit_cut(&self, ra: u64) -> Option<Cut> {
        let (el, er) = (self.l.exitc.as_ref()?, self.r.exitc.as_ref()?);
        let tl = self.ren_theta(ra, &el.vars, self.off_xl);
        let tr = self.ren_theta(ra, &er.vars, self.off_xr);
        let mut vars: Vec<u64> = el.vars.iter().map(|v| v + self.off_xl).collect();
        vars.extend(er.vars.iter().map(|v| v + self.off_xr));
        let mut slots_l: Vec<(P, u64, P)> = self
            .keep_l
            .iter()
            .map(|k| (k.0.clone(), 8, k.1.clone()))
            .collect();
        slots_l.extend(
            el.slots_l
                .iter()
                .map(|s| (ren(&tl, &s.0), s.1, ren(&tl, &s.2))),
        );
        let mut slots_r: Vec<(P, u64, P)> = self
            .keep_r
            .iter()
            .map(|k| (k.0.clone(), 8, k.1.clone()))
            .collect();
        slots_r.extend(
            er.slots_l
                .iter()
                .map(|s| (ren(&tr, &s.0), s.1, ren(&tr, &s.2))),
        );
        let mut facts: Vec<P> = el.facts.iter().map(|f| ren(&tl, f)).collect();
        facts.extend(er.facts.iter().map(|f| ren(&tr, f)));
        Some(Cut {
            pc_l: el.pc_l,
            pc_r: er.pc_l,
            k_l: 1,
            k_r: 1,
            vars,
            mem: self.m_x,
            regs_l: el.regs_l.iter().map(|q| (q.0, ren(&tl, &q.1))).collect(),
            regs_r: er.regs_l.iter().map(|q| (q.0, ren(&tr, &q.1))).collect(),
            facts,
            slots_l,
            slots_r,
            base_r: false,
            halves: [vec![], vec![]],
        })
    }

    /// The block's own checks (`Block.ok` without the exit cut's term checks).
    pub fn ok(
        &self,
        isa_l: &dyn Isa,
        isa_r: &dyn Isa,
        dec: &Dec,
        exits: &[u64],
    ) -> Result<(), String> {
        if self.l.zone != self.r.zone || self.l.zone_hi != self.r.zone_hi {
            return Err("the two sides' zones differ".into());
        }
        if self.l.zone + self.l.zone_hi != 0 {
            return Err("a block with a zone (frame words at the exit) is not modelled".into());
        }
        let el = self
            .l
            .check(isa_l, dec, exits, &self.out, &self.len)
            .map_err(|e| format!("left: {e}"))?;
        let er = self
            .r
            .check(isa_r, dec, exits, &self.out, &self.len)
            .map_err(|e| format!("right: {e}"))?;
        self.pair_check(isa_l, isa_r, dec, &el, &er)
            .map_err(|e| format!("per cell: {e}"))
    }
}

/// Lean `blockAt`: the block that starts at the cut.
fn block_at<'a>(blocks: &'a [Block], c: &Cut) -> Option<&'a Block> {
    blocks
        .iter()
        .find(|b| b.l.c.pc_l == c.pc_l && b.r.c.pc_l == c.pc_r)
}

/// `checkWithBlocks`, in words: `None` when it accepts, else the first failure.
pub(crate) fn check_with_blocks(
    pair: &Pair,
    dec: &Dec,
    x: &Cert,
    blocks: &[Block],
    ra: u64,
) -> Option<String> {
    let (nl, nr) = (pair.l.nslots(), pair.r.nslots());
    for (bi, b) in blocks.iter().enumerate() {
        if !x
            .cuts
            .iter()
            .any(|c| block_at(std::slice::from_ref(b), c).is_some())
        {
            return Some(format!("block {bi}: no cut at its start"));
        }
        if let Err(e) = b.ok(pair.l, pair.r, dec, &x.exits) {
            return Some(format!("block {bi}: {e}"));
        }
    }
    for (sl, sr, p, i) in pair.starts(x) {
        let nm = if i == usize::MAX {
            "entry".to_string()
        } else {
            format!("cut {i}")
        };
        let blk = (i != usize::MAX)
            .then(|| block_at(blocks, &x.cuts[i]))
            .flatten();
        let (sl, sr, p, nm) = match blk {
            None => (sl, sr, p, nm),
            Some(b) => {
                let e = b.entry_cut(ra, nl, nr);
                if !check_cut(pair.l, pair.r, dec, &with_carry(&e, ra), &sl, &sr, &p) {
                    let why = cut_why(pair.l, pair.r, dec, &with_carry(&e, ra), &sl, &sr, &p);
                    return Some(format!("{nm}: the block's start cut: {why}"));
                }
                let Some(xc) = b.exit_cut(ra) else {
                    return Some(format!("{nm}: the block needs `exit L|R …` on both sides"));
                };
                (
                    cut_side(nl, false, Some(xc.pc_l), &xc.regs_l, &xc.slots_l, xc.mem),
                    cut_side(nr, true, Some(xc.pc_r), &xc.regs_r, &xc.slots_r, xc.mem),
                    facts_path(&xc.facts),
                    format!("{nm} (from the block's exit cut)"),
                )
            }
        };
        if let Some(why) = pair.explain_from(dec, x, &nm, &sl, &sr, &p) {
            return Some(why);
        }
    }
    if !x
        .exits
        .iter()
        .all(|&a| !pair.l.in_dom(a) && !pair.r.in_dom(a))
    {
        return Some("an exit inside a region".into());
    }
    None
}

/// The block variables no register names are pinned to `0` (Lean's carry for `blockVars`):
/// here, dropped from the cut's variables and replaced by `0` in its terms.
fn with_carry(e: &Cut, _ra: u64) -> Cut {
    let named = |v: u64| {
        let vt = var(v);
        e.regs_l
            .iter()
            .chain(e.regs_r.iter())
            .any(|q| Rc::ptr_eq(&q.1, &vt))
    };
    let unpinned: Vec<u64> = e
        .vars
        .iter()
        .copied()
        .filter(|&v| (BLOCK_VAR..BLOCK_VAR + 32).contains(&v) && !named(v))
        .collect();
    let z = |t: &P| match &**t {
        Tm::Var(v) if unpinned.contains(v) => Some(lit(0)),
        _ => None,
    };
    let mut c = e.clone();
    c.vars.retain(|v| !unpinned.contains(v));
    c.regs_l = c.regs_l.iter().map(|q| (q.0, ren(&z, &q.1))).collect();
    c.regs_r = c.regs_r.iter().map(|q| (q.0, ren(&z, &q.1))).collect();
    c.facts = c.facts.iter().map(|f| ren(&z, f)).collect();
    c.slots_l = c
        .slots_l
        .iter()
        .map(|s| (ren(&z, &s.0), s.1, ren(&z, &s.2)))
        .collect();
    c.slots_r = c
        .slots_r
        .iter()
        .map(|s| (ren(&z, &s.0), s.1, ren(&z, &s.2)))
        .collect();
    c
}

/// A term for a report, cut to 1500 characters.
fn short(t: &P) -> String {
    let s = format!("{t:?}");
    if s.len() > 1500 {
        format!("{}…", &s[..1500])
    } else {
        s
    }
}

/// The byte at `a` of memory `m` under `p` (Lean `canon` and the reads through stores of
/// `eqUnder`): a one-byte store the path proves at `a` gives its value, one it proves elsewhere is
/// passed; else the load stays.
fn read_byte(dec: &Dec, p: &Path, m: &P, a: &P) -> P {
    let mut cur = m.clone();
    while let Tm::St(1, inner, b, v) = &*cur.clone() {
        match dec.dec(p, &eq_t(b, a)) {
            Some(true) => return nf(&rop(ROp::And, v, &lit(0xff))),
            Some(false) => cur = inner.clone(),
            None => break,
        }
    }
    nf(&ld(LdOp::Lbu, &cur, a))
}

/// Lean `ldAddrs`: the addresses of the loads in a term.
fn ld_addrs(t: &P, out: &mut Vec<P>) {
    match &**t {
        Tm::Ld(_, m, a) => {
            out.push(a.clone());
            ld_addrs(m, out);
            ld_addrs(a, out);
        }
        Tm::Rop(_, a, b) | Tm::Rwop(_, a, b) | Tm::Br(_, a, b) => {
            ld_addrs(a, out);
            ld_addrs(b, out);
        }
        Tm::Uop(_, a) | Tm::Sh(_, a, _) | Tm::Shw(_, a, _) | Tm::B2w(a) | Tm::Bnot(a) => {
            ld_addrs(a, out)
        }
        Tm::Uf(_, a, b, c) | Tm::Ite(a, b, c) | Tm::St(_, a, b, c) => {
            ld_addrs(a, out);
            ld_addrs(b, out);
            ld_addrs(c, out);
        }
        _ => {}
    }
}

/// Lean `canon`: load and store addresses to the first candidate the path proves equal.
pub(crate) fn canon(dec: &Dec, p: &Path, cands: &[P], t: &P) -> P {
    let pick = |a: &P| -> P {
        cands
            .iter()
            .find(|c| **c == *a || dec.dec(p, &eq_t(a, c)) == Some(true))
            .cloned()
            .unwrap_or_else(|| a.clone())
    };
    let mut f = |u: &P| -> Option<P> {
        match &**u {
            Tm::Ld(o, m, a) => {
                let (m2, a2) = (canon(dec, p, cands, m), canon(dec, p, cands, a));
                Some(ld(*o, &m2, &pick(&a2)))
            }
            Tm::St(w, m, a, v) => {
                let (m2, a2, v2) = (
                    canon(dec, p, cands, m),
                    canon(dec, p, cands, a),
                    canon(dec, p, cands, v),
                );
                Some(nf(&st(*w, &m2, &pick(&a2), &v2)))
            }
            _ => None,
        }
    };
    ren_mut(&mut f, t)
}
