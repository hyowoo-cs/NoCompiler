//! The generic checker's exploration and checks (Lean `Rel/Checker/Gen/Check.lean`,
//! `Rel/Certificate.lean`), with Rust's decisions ([`Dec`]): what the search runs on its
//! candidates. Lean's own check of the chosen certificate is the authority.

use super::*;
use crate::symbolic::arithmetic::norm::{nf, nf_not};

/// A cut point pair with its invariant (the fields of Lean's `Cut` the search fills).
#[derive(Clone, Debug)]
pub(crate) struct Cut {
    pub pc_l: u64,
    pub pc_r: u64,
    pub k_l: usize,
    pub k_r: usize,
    pub vars: Vec<u64>,
    pub mem: u64,
    pub regs_l: Vec<(usize, P)>,
    pub regs_r: Vec<(usize, P)>,
    pub facts: Vec<P>,
    pub slots_l: Vec<(P, u64, P)>,
    pub slots_r: Vec<(P, u64, P)>,
    pub base_r: bool,
    /// AArch64 vector-register halves, per side: the 8 byte slots of a half and its term (the
    /// byte bindings are in `regs_l`/`regs_r`; a half's variable is pinned to the bytes' word)
    pub halves: [Vec<([usize; 8], P)>; 2],
}

impl Cut {
    pub fn new(pc_l: u64, pc_r: u64, k_l: usize, k_r: usize, mem: u64) -> Cut {
        Cut {
            pc_l,
            pc_r,
            k_l,
            k_r,
            vars: vec![],
            mem,
            regs_l: vec![],
            regs_r: vec![],
            facts: vec![],
            slots_l: vec![],
            slots_r: vec![],
            base_r: false,
            halves: [vec![], vec![]],
        }
    }
}

#[derive(Clone, Debug)]
pub(crate) struct Cert {
    pub outs: Vec<usize>,
    pub zone: u64,
    pub pre: Vec<P>,
    pub cuts: Vec<Cut>,
    pub fuel: usize,
    /// `Cert.exits`: addresses outside both regions where a path ends (compared like a return).
    pub exits: Vec<u64>,
    /// `Cert.same` / `Cert.self`: callee entries a path ends at, continued after the call
    /// (Lean `callNext`, Gen/SameCall.lean).
    pub same: Vec<u64>,
    pub selfs: Vec<u64>,
    /// `Cert.frames`: named call sites (return address, frame bytes kept).
    pub frames: Vec<(u64, u64)>,
    /// `Cert.abi`: per `same` entry, the registers it reads and the results it determines.
    pub abi: Vec<(u64, Vec<usize>, Vec<usize>)>,
    /// `Cert.selfReads`: the function's own entry registers besides sp and x19–x29.
    pub self_reads: Vec<usize>,
}

impl Cert {
    pub fn new(outs: Vec<usize>, zone: u64, pre: Vec<P>) -> Cert {
        Cert {
            outs,
            zone,
            pre,
            cuts: vec![],
            fuel: 4096,
            exits: vec![],
            same: vec![],
            selfs: vec![],
            frames: vec![],
            abi: vec![],
            self_reads: vec![],
        }
    }

    /// The registers two calls of `p` must agree on (Lean `callIn`: `abiIn` for a `same` entry,
    /// `selfIn` for the function itself).
    fn call_in(&self, keep: &[usize], ra: usize, sp: usize, p: u64, r: usize) -> bool {
        if self.same.contains(&p) {
            match self.abi.iter().find(|a| a.0 == p) {
                None => true,
                Some((_, rd, _)) => r == sp || rd.contains(&r),
            }
        } else {
            self.self_in(keep, ra, sp, r)
        }
    }

    /// Lean `selfIn`.
    pub fn self_in(&self, keep: &[usize], ra: usize, sp: usize, r: usize) -> bool {
        self.self_reads.is_empty()
            || r == ra
            || r == sp
            || keep.contains(&r)
            || self.self_reads.contains(&r)
    }

    /// The registers two calls of `p` leave equal (Lean `callShared`).
    fn call_shared(&self, p: u64, r: usize) -> bool {
        if self.same.contains(&p) {
            match self.abi.iter().find(|a| a.0 == p) {
                None => true,
                Some((_, _, rs)) => rs.contains(&r),
            }
        } else {
            self.outs.contains(&r)
        }
    }

    fn is_callee(&self, p: u64) -> bool {
        self.same.contains(&p) || self.selfs.contains(&p)
    }

    /// `Cert.toLean` (no table: Lean builds it for the kernel).
    pub fn to_lean(&self) -> String {
        let reg = |q: &(usize, P)| format!("({}, {})", q.0, tm_lean(&q.1));
        let slot = |q: &(P, u64, P)| format!("({}, {}, {})", tm_lean(&q.0), q.1, tm_lean(&q.2));
        let cut = |c: &Cut| {
            format!(
                "{{ pcL := {}, pcR := {}, kL := {}, kR := {}, vars := {:?}, mem := {}, regsL := {}, regsR := {}, facts := {}, slotsL := {}, slotsR := {}, baseR := {} }}",
                hex_w(c.pc_l),
                hex_w(c.pc_r),
                c.k_l,
                c.k_r,
                c.vars,
                c.mem,
                list_lean(&c.regs_l, reg),
                list_lean(&c.regs_r, reg),
                list_lean(&c.facts, tm_lean),
                list_lean(&c.slots_l, slot),
                list_lean(&c.slots_r, slot),
                c.base_r
            )
        };
        format!(
            "{{ outs := {:?}, zone := {}, pre := {}, cuts := {} }}",
            self.outs,
            self.zone,
            list_lean(&self.pre, tm_lean),
            list_lean(&self.cuts, cut)
        )
    }
}

fn hex_w(w: u64) -> String {
    format!("0x{w:x}#64")
}

/// `cutMem`.
pub(crate) fn cut_mem(slots: &[(P, u64, P)], mv: u64) -> P {
    slots
        .iter()
        .rev()
        .fold(mvar(mv), |m, s| st(s.1, &m, &s.0, &s.2))
}

/// `cutSide`.
pub(crate) fn cut_side(
    n: usize,
    side: bool,
    pc: Option<u64>,
    regs: &[(usize, P)],
    slots: &[(P, u64, P)],
    mv: u64,
) -> Side {
    Side {
        pc,
        regs: (0..n)
            .map(|r| match regs.iter().find(|q| q.0 == r) {
                Some(q) => q.1.clone(),
                None => hv(side, r as u64),
            })
            .collect(),
        tags: vec![None; n],
        mem: cut_mem(slots, mv),
    }
}

/// `substUsing θ μ`.
pub(crate) fn subst(th: &dyn Fn(u64) -> Option<P>, mu: &dyn Fn(u64) -> Option<P>, t: &P) -> P {
    let s = |x: &P| subst(th, mu, x);
    match &**t {
        Tm::Var(i) => th(*i).unwrap_or_else(|| t.clone()),
        Tm::Mvar(j) => mu(*j).unwrap_or_else(|| t.clone()),
        Tm::Hv(..) | Tm::Lit(_) | Tm::Blit(_) => t.clone(),
        Tm::Rop(o, a, b) => rop(*o, &s(a), &s(b)),
        Tm::Rwop(o, a, b) => rwop(*o, &s(a), &s(b)),
        Tm::Uop(o, a) => mk(Tm::Uop(*o, s(a))),
        Tm::Sh(o, a, n) => sh(*o, &s(a), *n),
        Tm::Shw(o, a, n) => mk(Tm::Shw(*o, s(a), *n)),
        Tm::Ld(o, m, a) => ld(*o, &s(m), &s(a)),
        Tm::B2w(c) => b2w(&s(c)),
        Tm::Br(o, a, b) => br(*o, &s(a), &s(b)),
        Tm::Bnot(c) => bnot(&s(c)),
        Tm::Ite(c, a, b) => ite(&s(c), &s(a), &s(b)),
        Tm::St(w, m, a, v) => st(*w, &s(m), &s(a), &s(v)),
        Tm::Uf(k, a, b, c) => mk(Tm::Uf(*k, s(a), s(b), s(c))),
    }
}

fn or_t(x: &P, y: &P) -> P {
    ite(x, &blit(true), y)
}

fn and_t(xs: &[P]) -> P {
    match xs {
        [] => blit(true),
        [x] => x.clone(),
        [x, rest @ ..] => bnot(&or_t(&bnot(x), &bnot(&and_t(rest)))),
    }
}

/// `disjLits`.
fn disj_lits(a: &P, b: &P, ow: u64, w: u64) -> [Vec<P>; 2] {
    let add = |x: &P, k: u64| rop(ROp::Add, x, &lit(k));
    let (aw, bw) = (add(a, ow), add(b, w));
    let (al, bl) = (add(a, ow.wrapping_sub(1)), add(b, w.wrapping_sub(1)));
    let lt = |x: &P, y: &P| br(BrOp::Bltu, x, y);
    [
        vec![bnot(&lt(&bw, b)), bnot(&lt(a, &bw)), bnot(&lt(&al, a))],
        vec![bnot(&lt(&aw, a)), bnot(&lt(b, &aw)), bnot(&lt(&bl, b))],
    ]
}

/// `disjP` (one query for the whole condition: the solver splits the cases).
fn disj_p(dec: &Dec, p: &[(P, bool)], a: &P, ow: u64, b: &P, w: u64) -> bool {
    let cs = disj_lits(a, b, ow, w);
    // literal by literal first (small queries), then the disjunction
    cs.iter()
        .any(|conj| conj.iter().all(|l| dec.dec(p, l) == Some(true)))
        || {
            let t = cs
                .iter()
                .rev()
                .fold(blit(false), |acc, c| or_t(&and_t(c), &acc));
            dec.dec(p, &t) == Some(true)
        }
}

/// `resolveP`.
pub(crate) fn resolve_p(dec: &Dec, p: &[(P, bool)], op: LdOp, m: &P, a: &P) -> P {
    if let Tm::St(w, m2, b, _) = &**m {
        match lin(a).sub(&lin(b)).constant() {
            Some(k) => {
                if *w <= k && (k as u128) + (op.width() as u128) <= 1u128 << 64 {
                    resolve_p(dec, p, op, m2, a)
                } else {
                    nf(&ld(op, m, a))
                }
            }
            None => {
                if sep_covers(p, a, op.width(), b, *w) || disj_p(dec, p, a, op.width(), b, *w) {
                    resolve_p(dec, p, op, m2, a)
                } else if dec.dec(p, &br(BrOp::Beq, a, b)) == Some(true) {
                    nf(&ld(op, m, b))
                } else {
                    nf(&ld(op, m, a))
                }
            }
        }
    } else {
        // a table the path gives (`tableLd`)
        super::jump::table_ld(dec, p, op, m, a).unwrap_or_else(|| nf(&ld(op, m, a)))
    }
}

/// `rdP`: a word's top load read again under the path.
fn rd_p(dec: &Dec, p: &[(P, bool)], t: &P) -> P {
    match &**t {
        Tm::Ld(op, m, a) => resolve_p(dec, p, *op, m, a),
        _ => t.clone(),
    }
}

/// `sepOf`: the parts `(a, w, s, f)` of a private frame's fact (Lean `sepT`, `Gen.disjT`).
fn sep_of(t: &P) -> Option<(P, u64, P, u64)> {
    let Tm::Ite(c1, t1, _) = &**t else {
        return None;
    };
    let Tm::Ite(c2, _, _) = &**t1 else {
        return None;
    };
    let part = |c: &P| -> Option<(P, u64)> {
        let Tm::Bnot(x) = &**c else { return None };
        let Tm::Br(BrOp::Bltu, l, _) = &**x else {
            return None;
        };
        let Tm::Rop(ROp::Add, a, k) = &**l else {
            return None;
        };
        Some((a.clone(), k.as_lit()?))
    };
    let (a, w) = part(c1)?;
    let (s, f) = part(c2)?;
    Some((a, w, s, f))
}

/// `sepRegion`: `[x, x + n)` in `[a, a + w)` at a constant distance from `a`.
fn sep_region(x: &P, n: u64, a: &P, w: u64) -> bool {
    lin(x)
        .sub(&lin(a))
        .constant()
        .is_some_and(|j| (j as u128) + (n as u128) <= w as u128)
}

/// `sepCovers`: a path fact of the private frame's shape puts the load `[x, x + n)` in one of its
/// regions and the store `[b, b + w)` in the other.
fn sep_covers(p: &[(P, bool)], x: &P, n: u64, b: &P, w: u64) -> bool {
    p.iter().any(|q| {
        q.1 && sep_of(&q.0).is_some_and(|(a, aw, s, f)| {
            sep_region(x, n, &a, aw) && sep_region(b, w, &s, f)
                || sep_region(x, n, &s, f) && sep_region(b, w, &a, aw)
        })
    })
}

/// `andP`.
/// `hiB`: an upper bound on a word term's bits (`t < 2 ^ hiB t`).
fn hi_b(t: &P) -> u64 {
    use crate::symbolic::term::LdOp;
    match &**t {
        Tm::Lit(c) => {
            if *c == 0 {
                1
            } else {
                64 - u64::from(c.leading_zeros())
            }
        }
        Tm::Rop(ROp::And, a, b) => hi_b(a).min(hi_b(b)),
        Tm::Rop(ROp::Or, a, b) => hi_b(a).max(hi_b(b)),
        Tm::Rop(ROp::Add, a, b) => hi_b(a).max(hi_b(b)).saturating_add(1),
        // a power of two: exactly its bits below (Lean `hiB`'s `.rop .mul (.lit c) a`)
        Tm::Rop(ROp::Mul, c, a) if matches!(**c, Tm::Lit(_)) => {
            let Tm::Lit(c) = **c else { unreachable!() };
            let l = if c == 0 {
                0
            } else {
                63 - u64::from(c.leading_zeros())
            };
            let bits = if c != 0 && c.is_power_of_two() {
                l
            } else {
                l + 1
            };
            bits.saturating_add(hi_b(a))
        }
        Tm::Rop(ROp::Mul, a, b) => hi_b(a).saturating_add(hi_b(b)),
        Tm::Sh(ShOp::Srli, a, k) => hi_b(a).saturating_sub(*k),
        Tm::Sh(ShOp::Slli, a, k) => hi_b(a).saturating_add(*k),
        Tm::Ld(LdOp::Lbu, ..) => 8,
        Tm::Ld(LdOp::Lhu, ..) => 16,
        Tm::Ld(LdOp::Lwu, ..) => 32,
        _ => 64,
    }
}

/// `keepsB`: `a`'s bits all lie in the constant `c`.
fn keeps_b(a: &P, c: u64) -> bool {
    let n = hi_b(a);
    n < 64 && ((1u64 << n) - 1) & !c == 0
}

/// `loB`: guaranteed zero low bits of a word term.
fn lo_b(t: &P) -> u64 {
    match &**t {
        Tm::Rop(ROp::Mul, c, _) if matches!(**c, Tm::Lit(_)) => {
            let Tm::Lit(c) = **c else { unreachable!() };
            if c != 0 && c.is_power_of_two() {
                u64::from(c.trailing_zeros())
            } else {
                0
            }
        }
        Tm::Sh(ShOp::Slli, _, k) => *k,
        Tm::Rop(ROp::And, a, b) => lo_b(a).max(lo_b(b)),
        Tm::Rop(ROp::Or, a, b) => lo_b(a).min(lo_b(b)),
        _ => 0,
    }
}

/// `c < 2 ^ n`.
fn below(c: u64, n: u64) -> bool {
    n >= 64 || c < (1u64 << n)
}

/// `dropHigh`: the `or` operands above the constant `c` dropped.
fn drop_high(c: u64, t: &P) -> P {
    match &**t {
        Tm::Rop(ROp::Or, x, y) => {
            if below(c, lo_b(y)) {
                drop_high(c, x)
            } else if below(c, lo_b(x)) {
                drop_high(c, y)
            } else {
                t.clone()
            }
        }
        _ => t.clone(),
    }
}

/// `andLit`.
fn and_lit(dec: &Dec, p: &[(P, bool)], a: &P, c: u64, swap: bool) -> P {
    let a = drop_high(c, a);
    if a.is_w()
        && (keeps_b(&a, c)
            || dec.dec(p, &br(BrOp::Beq, &rop(ROp::And, &a, &lit(!c)), &lit(0))) == Some(true))
    {
        a
    } else if swap {
        rop(ROp::And, &lit(c), &a)
    } else {
        rop(ROp::And, &a, &lit(c))
    }
}

fn and_p(dec: &Dec, p: &[(P, bool)], a: &P, b: &P) -> P {
    match (&**a, &**b) {
        (_, Tm::Lit(c)) => and_lit(dec, p, a, *c, false),
        (Tm::Lit(c), _) => and_lit(dec, p, b, *c, true),
        _ => rop(ROp::And, a, b),
    }
}

/// `simpP`.
pub(crate) fn simp_p(dec: &Dec, p: &[(P, bool)], t: &P) -> P {
    let s = |x: &P| simp_p(dec, p, x);
    match &**t {
        Tm::Ite(c, a, b) => {
            let c2 = s(c);
            match dec.dec(p, &c2) {
                Some(true) => s(a),
                Some(false) => s(b),
                None => ite(&c2, &s(a), &s(b)),
            }
        }
        Tm::Rop(ROp::And, a, b) => and_p(dec, p, &s(a), &s(b)),
        Tm::Rop(o, a, b) => rop(*o, &s(a), &s(b)),
        Tm::Rwop(o, a, b) => rwop(*o, &s(a), &s(b)),
        Tm::Uop(o, a) => mk(Tm::Uop(*o, s(a))),
        Tm::Sh(o, a, n) => sh(*o, &s(a), *n),
        Tm::Shw(o, a, n) => mk(Tm::Shw(*o, s(a), *n)),
        Tm::Ld(o, m, a) => resolve_p(dec, p, *o, &s(m), &s(a)),
        Tm::B2w(c) => {
            let c2 = s(c);
            match dec.dec(p, &c2) {
                Some(b) => lit(bool64(b)),
                None => b2w(&c2),
            }
        }
        Tm::Br(o, a, b) => br(*o, &s(a), &s(b)),
        Tm::Bnot(c) => bnot(&s(c)),
        Tm::St(w, m, a, v) => st(*w, &s(m), &s(a), &s(v)),
        _ => t.clone(),
    }
}

/// `iteCond`.
fn ite_cond(t: &P) -> Option<P> {
    match &**t {
        Tm::Ite(c, _, _) => Some(c.clone()),
        Tm::Rop(_, a, b) | Tm::Rwop(_, a, b) | Tm::Br(_, a, b) | Tm::Ld(_, a, b) => {
            ite_cond(a).or_else(|| ite_cond(b))
        }
        Tm::Uop(_, a) | Tm::Sh(_, a, _) | Tm::Shw(_, a, _) | Tm::B2w(a) | Tm::Bnot(a) => {
            ite_cond(a)
        }
        Tm::St(_, m, a, v) => ite_cond(m).or_else(|| ite_cond(a)).or_else(|| ite_cond(v)),
        _ => None,
    }
}

/// Lean `pathLits`: `(t, c)` for a condition `lin e == 0` on the path whose sum is the one atom
/// `t` with coefficient 1 (`t = c`).
fn path_lits(p: &[(P, bool)]) -> Vec<(P, u64)> {
    p.iter()
        .filter_map(|(q, b)| match &**q {
            Tm::Br(BrOp::Beq, e, z) if *b && z.as_lit() == Some(0) => {
                let l = crate::symbolic::arithmetic::norm::lin(e);
                match l.ts.as_slice() {
                    [(1, t)] => Some((t.clone(), l.c.wrapping_neg())),
                    _ => None,
                }
            }
            _ => None,
        })
        .collect()
}

/// Lean `litSubst`: each word subterm the list fixes replaced by its constant (memoized over the
/// shared term).
fn lit_subst(l: &[(P, u64)], t: &P, memo: &mut HashMap<*const Tm, P>) -> P {
    if let Some(r) = memo.get(&Rc::as_ptr(t)) {
        return r.clone();
    }
    let r = if let Some((_, c)) = l.iter().find(|(k, _)| Rc::ptr_eq(k, t) && t.is_w()) {
        lit(*c)
    } else {
        let mut s = |x: &P| lit_subst(l, x, memo);
        match &**t {
            Tm::Rop(o, a, b) => rop(*o, &s(a), &s(b)),
            Tm::Rwop(o, a, b) => rwop(*o, &s(a), &s(b)),
            Tm::Uop(o, a) => mk(Tm::Uop(*o, s(a))),
            Tm::Sh(o, a, n) => sh(*o, &s(a), *n),
            Tm::Shw(o, a, n) => mk(Tm::Shw(*o, s(a), *n)),
            Tm::Ld(o, m, a) => {
                let m = s(m);
                ld(*o, &m, &s(a))
            }
            Tm::Ite(c, a, b) => {
                let c = s(c);
                let a = s(a);
                ite(&c, &a, &s(b))
            }
            Tm::Br(o, a, b) => {
                let a = s(a);
                br(*o, &a, &s(b))
            }
            Tm::Bnot(c) => bnot(&s(c)),
            Tm::B2w(c) => b2w(&s(c)),
            Tm::St(w, m, a, v) => {
                let m = s(m);
                let a = s(a);
                st(*w, &m, &a, &s(v))
            }
            _ => t.clone(),
        }
    };
    memo.insert(Rc::as_ptr(t), r.clone());
    r
}

/// Lean `litsP`: `litSubst` with the path's constants.
fn lits_p(p: &[(P, bool)], t: &P) -> P {
    let l = path_lits(p);
    if l.is_empty() {
        t.clone()
    } else {
        lit_subst(&l, t, &mut HashMap::new())
    }
}

/// Lean `lo32`: the low 32 bits of a word term as those of `lwu(m, p) << s`: `(s, m, p)`.
fn lo32(t: &P) -> Option<(u64, P, P)> {
    use crate::symbolic::term::{LdOp, RWOp};
    match &**t {
        Tm::Ld(LdOp::Lwu, m, p) => Some((0, m.clone(), p.clone())),
        Tm::Rop(ROp::Mul, c, x) if matches!(**c, Tm::Lit(_)) => {
            let Tm::Lit(c) = **c else { unreachable!() };
            if c != 0 && c.is_power_of_two() {
                lo32(x).map(|(s, m, p)| (s + u64::from(c.trailing_zeros()), m, p))
            } else {
                None
            }
        }
        Tm::Rop(ROp::And, c, x) if matches!(**c, Tm::Lit(_)) => {
            (c.as_lit() == Some(0xffff_ffff)).then(|| lo32(x)).flatten()
        }
        Tm::Rop(ROp::And, x, c) if matches!(**c, Tm::Lit(_)) => {
            (c.as_lit() == Some(0xffff_ffff)).then(|| lo32(x)).flatten()
        }
        Tm::Rop(ROp::Or, x, y) => {
            if 32 <= lo_b(y) {
                lo32(x)
            } else if 32 <= lo_b(x) {
                lo32(y)
            } else {
                None
            }
        }
        Tm::Rwop(RWOp::Addw, x, c) if matches!(**c, Tm::Lit(_)) => {
            (c.as_lit() == Some(0)).then(|| lo32(x)).flatten()
        }
        Tm::Sh(ShOp::Srli, o, 32) => match &**o {
            Tm::Rop(ROp::Or, x, my) => match &**my {
                Tm::Rop(ROp::Mul, c, y) if c.as_lit() == Some(0x1_0000_0000) && hi_b(x) <= 32 => {
                    lo32(y)
                }
                _ => None,
            },
            _ => None,
        },
        _ => None,
    }
}

/// Lean `sextB`: `srai(addw(t, 0), 24)` with the low 32 bits of `t` those of
/// `lwu(m, p) << 8 (3 - k)` is `lb(m, p + k)`; bottom up (memoized over the shared term).
fn sext_b(t: &P, memo: &mut HashMap<*const Tm, P>) -> P {
    use crate::symbolic::term::{LdOp, RWOp};
    if let Some(r) = memo.get(&Rc::as_ptr(t)) {
        return r.clone();
    }
    let r = match &**t {
        Tm::Sh(ShOp::Srai, a, n) => {
            let a = sext_b(a, memo);
            let rw = if *n == 24 {
                match &*a {
                    Tm::Rwop(RWOp::Addw, x, z) if z.as_lit() == Some(0) => match lo32(x) {
                        Some((s, m, p)) if matches!(s, 0 | 8 | 16 | 24) => {
                            Some(ld(LdOp::Lb, &m, &rop(ROp::Add, &p, &lit(3 - s / 8))))
                        }
                        _ => None,
                    },
                    _ => None,
                }
            } else {
                None
            };
            rw.unwrap_or_else(|| sh(ShOp::Srai, &a, *n))
        }
        Tm::Rop(o, a, b) => rop(*o, &sext_b(a, memo), &sext_b(b, memo)),
        Tm::Rwop(o, a, b) => rwop(*o, &sext_b(a, memo), &sext_b(b, memo)),
        Tm::Uop(o, a) => mk(Tm::Uop(*o, sext_b(a, memo))),
        Tm::Sh(o, a, n) => sh(*o, &sext_b(a, memo), *n),
        Tm::Shw(o, a, n) => mk(Tm::Shw(*o, sext_b(a, memo), *n)),
        Tm::Ite(c, a, b) => ite(c, &sext_b(a, memo), &sext_b(b, memo)),
        _ => t.clone(),
    };
    memo.insert(Rc::as_ptr(t), r.clone());
    r
}

/// Lean `normB`: the normal form with `sextB`, normalized again when it changed something.
fn norm_b(t: &P) -> P {
    let t2 = sext_b(t, &mut HashMap::new());
    if Rc::ptr_eq(&t2, t) {
        t.clone()
    } else {
        norm(&t2)
    }
}

/// `eqUnder`.
pub(crate) fn eq_under(dec: &Dec, n: usize, p: &[(P, bool)], a: &P, b: &P) -> bool {
    if n == 0 {
        return false;
    }
    if Rc::ptr_eq(&norm(a), &norm(b)) {
        return true;
    }
    // first the terms as they are (a path fact names the path's variables), then with the path's
    // constants substituted (Lean `eqUnder`)
    // both forms built before the decider is asked (Lean `eqUnder`: its last query is the
    // comparison a goal log keeps)
    let a0 = norm(&simp_p(dec, p, a));
    let b0 = norm(&simp_p(dec, p, b));
    if Rc::ptr_eq(&a0, &b0) {
        return true;
    }
    let a2 = norm_b(&norm(&simp_p(dec, p, &lits_p(p, a))));
    let b2 = norm_b(&norm(&simp_p(dec, p, &lits_p(p, b))));
    if Rc::ptr_eq(&a2, &b2)
        || dec.dec(p, &br(BrOp::Beq, &a0, &b0)) == Some(true)
        || ((!Rc::ptr_eq(&a2, &a0) || !Rc::ptr_eq(&b2, &b0))
            && dec.dec(p, &br(BrOp::Beq, &a2, &b2)) == Some(true))
    {
        return true;
    }
    match split_cond(&a2, &b2) {
        Some(c) => {
            let (l, pol) = lit_of(&norm(&c));
            let mut p1 = vec![(l.clone(), pol)];
            p1.extend_from_slice(p);
            let mut p2 = vec![(l, !pol)];
            p2.extend_from_slice(p);
            eq_under(dec, n - 1, &p1, a, b) && eq_under(dec, n - 1, &p2, a, b)
        }
        None => false,
    }
}

/// Lean `iteOccUpTo`: `acc` plus the `ite` occurrences of `t`, stopping once past `k`.
fn ite_occ_up_to(k: usize, t: &P, acc: usize) -> usize {
    if acc > k {
        return acc;
    }
    match &**t {
        Tm::Ite(c, a, b) => {
            let acc = ite_occ_up_to(k, c, acc + 1);
            let acc = ite_occ_up_to(k, a, acc);
            ite_occ_up_to(k, b, acc)
        }
        Tm::Rop(_, a, b) | Tm::Rwop(_, a, b) | Tm::Br(_, a, b) | Tm::Ld(_, a, b) => {
            ite_occ_up_to(k, b, ite_occ_up_to(k, a, acc))
        }
        Tm::Uop(_, a) | Tm::Sh(_, a, _) | Tm::Shw(_, a, _) | Tm::B2w(a) | Tm::Bnot(a) => {
            ite_occ_up_to(k, a, acc)
        }
        Tm::St(_, m, a, v) | Tm::Uf(_, m, a, v) => {
            ite_occ_up_to(k, v, ite_occ_up_to(k, a, ite_occ_up_to(k, m, acc)))
        }
        _ => acc,
    }
}

/// Lean `splitCond`: no case split past 128 `ite` occurrences.
fn split_cond(a: &P, b: &P) -> Option<P> {
    if ite_occ_up_to(128, b, ite_occ_up_to(128, a, 0)) > 128 {
        return None;
    }
    ite_cond(a).or_else(|| ite_cond(b))
}

/// `byteAt`.
fn byte_at(m: &P, a: &P, i: u64) -> P {
    nf(&ld(LdOp::Lbu, m, &nf(&rop(ROp::Add, a, &lit(i)))))
}

/// Gen's `memEq`.
pub(crate) fn mem_eq(
    isa: &dyn Isa,
    eq: &dyn Fn(&P, &P) -> bool,
    z: Option<u64>,
    ml: &P,
    mr: &P,
) -> bool {
    if Rc::ptr_eq(ml, mr) {
        return true;
    }
    if !Rc::ptr_eq(&mem_base(ml), &mem_base(mr)) {
        return false;
    }
    let mut all = stores(ml);
    all.extend(stores(mr));
    all.iter().all(|(a, w)| {
        z.is_some_and(|z| in_zone(isa.sp(), z, a, *w))
            || ((*w == 2 || *w == 4 || *w == 8)
                && eq(
                    &nf(&ld(ld_of_width(*w), ml, a)),
                    &nf(&ld(ld_of_width(*w), mr, a)),
                ))
            || (0..*w).all(|i| eq(&byte_at(ml, a, i), &byte_at(mr, a, i)))
            || {
                trace(|| {
                    format!(
                        "mem_eq: differ at {a:?} ({w} bytes): {:?} vs {:?}",
                        nf(&ld(ld_of_width(*w), ml, a)),
                        nf(&ld(ld_of_width(*w), mr, a))
                    )
                });
                false
            }
    })
}

/// Where the cuts of one side stop a segment.
pub(crate) struct Cfg<'a> {
    pub isa: &'a dyn Isa,
    pub cuts: Vec<(u64, usize)>,
    pub exits: Vec<u64>,
    /// the read-only facts (Lean `Isa.memFacts`, self calls' `roFacts`): stated about the
    /// current memory, for table reads (`ldT`)
    pub ro: Vec<P>,
}

/// Whether the certificate's read-only `pre` facts hold in every state (self calls: Lean
/// `isaS`'s `memFacts`).
/// How many calls in a row a segment continues after (Lean `callDepth`).
const CALL_DEPTH: usize = 16;

/// The next block of fresh variables after a call (far above the slots' and cuts' variables).
static FRESH: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(1 << 40);

pub(crate) static RO: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

/// The most path ends one exploration may return.
const PATH_CAP: usize = 4096;

/// `explore`: every path from `σ` to a return or a cut point (`None`: a path leaves the domain,
/// needs an unsupported instruction or runs out of fuel).
fn trace(f: impl FnOnce() -> String) {
    if std::env::var_os("REL_SEARCH_TRACE").is_some() {
        eprintln!("{}", f());
    }
}

pub(crate) fn explore(
    k: &Cfg,
    dec: &Dec,
    fuel: usize,
    cnt: Vec<(u64, usize)>,
    s: Side,
    p: Path,
) -> Option<Vec<(Side, Path)>> {
    let mut fuel = fuel;
    let mut cnt = cnt;
    let mut s = s;
    loop {
        if fuel == 0 {
            trace(|| "explore: out of fuel".into());
            return None;
        }
        fuel -= 1;
        let Some(pc) = s.pc else {
            return Some(vec![(s, p)]);
        };
        if !k.isa.in_dom(pc) {
            trace(|| format!("explore: {pc:#x} outside the code"));
            return None;
        }
        // `ldT`: a table the read-only facts give on the load's own memory term, else `ldf`
        let fs = super::jump::ro_facts(&k.ro, &s.mem);
        let ldf = |op: LdOp, m: &P, a: &P| {
            if !fs.is_empty()
                && let Some(t) = super::jump::table_ld_f(dec, &p, &fs, op, m, a)
            {
                return t;
            }
            resolve_p(dec, &p, op, m, a)
        };
        // `arrive`: stop at a return or the visit of a cut point that ends the segment
        let arrive = |cnt: &Vec<(u64, usize)>, s: &Side| -> Option<Vec<(u64, usize)>> {
            let q = s.pc?;
            if k.exits.contains(&q) {
                return None;
            }
            match k.cuts.iter().find(|c| c.0 == q) {
                Some(&(_, n)) => {
                    let m = cnt.iter().find(|c| c.0 == q).map(|c| c.1).unwrap_or(0) + 1;
                    if n <= m {
                        None
                    } else {
                        let mut c2 = vec![(q, m)];
                        c2.extend(cnt.iter().cloned());
                        Some(c2)
                    }
                }
                None => Some(cnt.clone()),
            }
        };
        match k.isa.sym(pc, &s, &ldf, &|a| k.exits.contains(&a)) {
            Res::Stuck => {
                if std::env::var("REL_SEARCH_TRACE").as_deref() == Ok("2") {
                    for (c, b) in &p {
                        eprintln!("  path {b}: {}", tm_lean(c));
                    }
                }
                trace(|| {
                    let regs: Vec<String> = [0usize, 1, 29, 30, 31]
                        .into_iter()
                        .map(|r| format!("x{r} = {:?}", s.regs.get(r)))
                        .collect();
                    format!(
                        "explore: stuck at {pc:#x}; {}; mem {:?}",
                        regs.join("; "),
                        s.mem
                    )
                });
                return None;
            }
            Res::Dead => return Some(vec![]),
            // `arriveCases`: each case the path does not refute, on its own path
            Res::Cases(bs) => {
                let mut out = Vec::new();
                for (c, side) in bs {
                    // `decCase`: an assumption `ite(c, true, false)` goes on the path undecided
                    let assumed = matches!(&*c, Tm::Ite(_, t, f)
                        if matches!(**t, Tm::Blit(true)) && matches!(**f, Tm::Blit(false)));
                    let d = if assumed { None } else { dec.dec(&p, &c) };
                    let p2 = match d {
                        Some(false) => continue,
                        Some(true) => p.clone(),
                        None => {
                            let (l, pol) = lit_of(&c);
                            let mut p2 = vec![(l, pol)];
                            p2.extend(p.iter().cloned());
                            p2
                        }
                    };
                    match arrive(&cnt, &side) {
                        None => out.push((side, p2)),
                        Some(c2) => out.extend(explore(k, dec, fuel, c2, side, p2)?),
                    }
                }
                if out.len() > PATH_CAP {
                    trace(|| "explore: too many paths".into());
                    return None;
                }
                return Some(out);
            }
            Res::Next(s2) => match arrive(&cnt, &s2) {
                None => return Some(vec![(s2, p)]),
                Some(c2) => {
                    cnt = c2;
                    s = s2;
                }
            },
            Res::Fork(c, t, f) => match dec.dec(&p, &c) {
                Some(true) => match arrive(&cnt, &t) {
                    None => return Some(vec![(t, p)]),
                    Some(c2) => {
                        cnt = c2;
                        s = t;
                    }
                },
                Some(false) => match arrive(&cnt, &f) {
                    None => return Some(vec![(f, p)]),
                    Some(c2) => {
                        cnt = c2;
                        s = f;
                    }
                },
                None => {
                    let (l, pol) = lit_of(&c);
                    let go = |side: Side, b: bool| -> Option<Vec<(Side, Path)>> {
                        let mut p2 = vec![(l.clone(), b)];
                        p2.extend(p.iter().cloned());
                        match arrive(&cnt, &side) {
                            None => Some(vec![(side, p2)]),
                            Some(c2) => explore(k, dec, fuel, c2, side, p2),
                        }
                    };
                    let a = go(t, pol)?;
                    let b = go(f, !pol)?;
                    if a.len() + b.len() > PATH_CAP {
                        trace(|| "explore: too many paths".into());
                        return None;
                    }
                    let mut out = a;
                    out.extend(b);
                    return Some(out);
                }
            },
        }
    }
}

/// The search's steps per path (the certificate keeps Lean's fuel): a loop left without a cut
/// is unrolled until the fuel runs out, and with symbolic bounds that costs seconds per try.
const SEARCH_FUEL: usize = 1024;

/// `sideRun`.
pub(crate) fn side_run(
    k: &Cfg,
    dec: &Dec,
    fuel: usize,
    step: bool,
    s: &Side,
    p: &Path,
) -> Option<Vec<(Side, Path)>> {
    if step {
        explore(k, dec, fuel, vec![], s.clone(), p.clone())
    } else {
        Some(vec![(s.clone(), p.clone())])
    }
}

pub(crate) fn cfg_l<'a>(isa: &'a dyn Isa, x: &Cert) -> Cfg<'a> {
    Cfg {
        isa,
        cuts: x.cuts.iter().map(|c| (c.pc_l, c.k_l)).collect(),
        exits: [&x.exits[..], &x.same[..], &x.selfs[..]].concat(),
        ro: if RO.load(std::sync::atomic::Ordering::Relaxed) {
            x.pre.clone()
        } else {
            vec![]
        },
    }
}

pub(crate) fn cfg_r<'a>(isa: &'a dyn Isa, x: &Cert) -> Cfg<'a> {
    Cfg {
        isa,
        cuts: x.cuts.iter().map(|c| (c.pc_r, c.k_r)).collect(),
        exits: [&x.exits[..], &x.same[..], &x.selfs[..]].concat(),
        ro: if RO.load(std::sync::atomic::Ordering::Relaxed) {
            x.pre.clone()
        } else {
            vec![]
        },
    }
}

/// The two sides of one program (code and entry).
pub(crate) struct Pair<'a> {
    pub l: &'a dyn Isa,
    pub r: &'a dyn Isa,
    pub el: u64,
    pub er: u64,
}

impl Pair<'_> {
    /// `segEnds`: the pairs of path ends of one segment.
    #[allow(clippy::too_many_arguments)]
    pub fn seg_ends(
        &self,
        dec: &Dec,
        x: &Cert,
        sl: &Side,
        sr: &Side,
        p: &Path,
        st_l: bool,
        st_r: bool,
    ) -> Option<Vec<(Side, Side, Path)>> {
        let outs_l = side_run(&cfg_l(self.l, x), dec, x.fuel.min(SEARCH_FUEL), st_l, sl, p)?;
        let mut out = Vec::new();
        let kr = cfg_r(self.r, x);
        for (ol, pl) in outs_l {
            for (or, pr) in side_run(&kr, dec, x.fuel.min(SEARCH_FUEL), st_r, sr, &pl)? {
                out.push((ol.clone(), or, pr));
            }
        }
        Some(out)
    }

    /// The starts of the segments: the entry, then each cut.
    pub fn starts(&self, x: &Cert) -> Vec<(Side, Side, Path, usize)> {
        let (nl, nr) = (self.l.nslots(), self.r.nslots());
        // the right entry's registers the function need not read get their own variables
        // (Lean `rightS (selfIn X keep sp)`)
        let mut er = entry_side(nr, self.er);
        let keep = self.l.keep();
        for (r, t) in er.regs.iter_mut().enumerate().take(32) {
            if !x.self_in(&keep, self.l.ra(), self.l.sp(), r) {
                *t = var((1 << 39) + r as u64);
            }
        }
        let mut v = vec![(entry_side(nl, self.el), er, facts_path(&x.pre), usize::MAX)];
        for (i, c) in x.cuts.iter().enumerate() {
            v.push((
                cut_side(nl, false, Some(c.pc_l), &c.regs_l, &c.slots_l, c.mem),
                cut_side(nr, true, Some(c.pc_r), &c.regs_r, &c.slots_r, c.mem),
                facts_path(&c.facts),
                i,
            ));
        }
        v
    }
}

/// `cutIdx`.
pub(crate) fn cut_idx(x: &Cert, sl: &Side, sr: &Side) -> Option<usize> {
    match (sl.pc, sr.pc) {
        (Some(a), Some(b)) => x.cuts.iter().position(|c| c.pc_l == a && c.pc_r == b),
        _ => None,
    }
}

/// `Cut.base`.
fn cut_base(c: &Cut, sl: &Side, sr: &Side) -> P {
    if c.base_r {
        sr.mem.clone()
    } else {
        sl.mem.clone()
    }
}

/// `pinnedIn`.
fn pinned_in(vs: &[u64], th: &HashMap<u64, P>, t: &P) -> bool {
    let f = |x: &P| pinned_in(vs, th, x);
    match &**t {
        Tm::Var(i) => !vs.contains(i) || th.contains_key(i),
        Tm::Rop(_, a, b) | Tm::Rwop(_, a, b) | Tm::Br(_, a, b) | Tm::Ld(_, a, b) => f(a) && f(b),
        Tm::Uop(_, a) | Tm::Sh(_, a, _) | Tm::Shw(_, a, _) | Tm::B2w(a) | Tm::Bnot(a) => f(a),
        Tm::Uf(_, a, b, c) | Tm::Ite(a, b, c) | Tm::St(_, a, b, c) => f(a) && f(b) && f(c),
        _ => true,
    }
}

/// `LinW.divBy`.
fn div_by(k: u64, x: &LinW) -> Option<LinW> {
    let d = |c: u64| -> Option<u64> {
        if k.wrapping_mul(k) == 1 {
            Some(k.wrapping_mul(c))
        } else if k != 0 && k.wrapping_mul(c / k) == c {
            Some(c / k)
        } else {
            None
        }
    };
    let c = d(x.c)?;
    let ts =
        x.ts.iter()
            .map(|(a, t)| d(*a).map(|b| (b, t.clone())))
            .collect::<Option<Vec<_>>>()?;
    Some(LinW { c, ts })
}

/// `pin`: the values of the cut's variables at the end of a segment.
pub(crate) fn pin(c: &Cut, sl: &Side, sr: &Side) -> HashMap<u64, P> {
    let mut th: HashMap<u64, P> = HashMap::new();
    for &v in &c.vars {
        let vt = var(v);
        let t = if let Some(q) = c.regs_l.iter().find(|q| Rc::ptr_eq(&q.1, &vt)) {
            Some(sl.get(q.0))
        } else if let Some(q) = c.regs_r.iter().find(|q| Rc::ptr_eq(&q.1, &vt)) {
            Some(sr.get(q.0))
        } else if let Some((h, st)) = [(&c.halves[0], sl), (&c.halves[1], sr)]
            .into_iter()
            .find_map(|(hs, st)| Some((hs.iter().find(|h| Rc::ptr_eq(&h.1, &vt))?, st)))
        {
            // the half's word from its 8 bytes
            let mut w = rop(ROp::And, &st.get(h.0[0]), &lit(0xff));
            for (k, &b) in h.0.iter().enumerate().skip(1) {
                let byte = rop(ROp::And, &st.get(b), &lit(0xff));
                w = rop(ROp::Or, &w, &sh(ShOp::Slli, &byte, 8 * k as u64));
            }
            Some(nf(&w))
        } else if let Some(s) = c.slots_l.iter().find(|s| Rc::ptr_eq(&s.2, &vt)) {
            Some(nf(&ld(ld_of_width(s.1), &sl.mem, &s.0)))
        } else {
            c.slots_r
                .iter()
                .find(|s| Rc::ptr_eq(&s.2, &vt))
                .map(|s| nf(&ld(ld_of_width(s.1), &sr.mem, &s.0)))
        };
        if let Some(t) = t {
            th.insert(v, t);
        }
    }
    let mu = |j: u64| memories(c, sl, sr, j);
    for _ in 0..c.vars.len() {
        let prev = th.clone();
        for &v in &c.vars {
            if prev.contains_key(&v) {
                continue;
            }
            // `pinLin`
            let vt = var(v);
            let found = c.regs_l.iter().find_map(|q| {
                let l = lin(&q.1);
                let (k, _) = l.ts.iter().find(|a| Rc::ptr_eq(&a.1, &vt))?;
                let rest = LinW {
                    c: l.c,
                    ts: l
                        .ts
                        .iter()
                        .filter(|a| !Rc::ptr_eq(&a.1, &vt))
                        .cloned()
                        .collect(),
                };
                let rt = rest.to_tm();
                if !pinned_in(&c.vars, &prev, &rt) {
                    return None;
                }
                let thf = |i: u64| prev.get(&i).cloned();
                let d = lin(&sl.get(q.0)).sub(&lin(&subst(&thf, &mu, &rt)));
                div_by(*k, &d).map(|x| x.to_tm())
            });
            if let Some(t) = found {
                th.insert(v, t);
            }
        }
    }
    th
}

/// `Cut.memories`.
pub(crate) fn memories(c: &Cut, sl: &Side, sr: &Side, j: u64) -> Option<P> {
    (j == c.mem).then(|| cut_base(c, sl, sr))
}

/// `isWT`.
fn is_wt(t: &P) -> bool {
    match &**t {
        Tm::Ite(_, a, b) => is_wt(a) && is_wt(b),
        _ => t.is_w(),
    }
}

/// `checkCut`.
pub(crate) fn check_cut(
    isa_l: &dyn Isa,
    isa_r: &dyn Isa,
    dec: &Dec,
    c: &Cut,
    sl: &Side,
    sr: &Side,
    p: &Path,
) -> bool {
    let th = pin(c, sl, sr);
    let thf = |i: u64| th.get(&i).cloned();
    let mu = |j: u64| memories(c, sl, sr, j);
    let su = |t: &P| subst(&thf, &mu, t);
    let eq = |a: &P, b: &P| eq_under(dec, 4, p, a, b);
    // the memories' words read again under the path (Lean `eqP`, `rdP`)
    let eq_p = |a: &P, b: &P| eq_under(dec, 4, p, &rd_p(dec, p, a), &rd_p(dec, p, b));
    c.vars.iter().all(|v| th.get(v).is_some_and(is_wt))
        && matches!(&*cut_base(c, sl, sr), Tm::Mvar(_) | Tm::St(..))
        && c.regs_l.iter().all(|q| eq(&su(&q.1), &sl.get(q.0)))
        && c.regs_r.iter().all(|q| eq(&su(&q.1), &sr.get(q.0)))
        && mem_eq(
            isa_l,
            &eq_p,
            None,
            &su(&cut_mem(&c.slots_l, c.mem)),
            &sl.mem,
        )
        && mem_eq(
            isa_r,
            &eq_p,
            None,
            &su(&cut_mem(&c.slots_r, c.mem)),
            &sr.mem,
        )
        && c.facts
            .iter()
            .all(|f| dec.dec(p, &norm(&simp_p(dec, p, &su(f)))) == Some(true))
}

/// Which part of `check_cut` fails, in words (for `explain`): the same checks in order.
pub(crate) fn cut_why(
    isa_l: &dyn Isa,
    isa_r: &dyn Isa,
    dec: &Dec,
    c: &Cut,
    sl: &Side,
    sr: &Side,
    p: &Path,
) -> String {
    let th = pin(c, sl, sr);
    let thf = |i: u64| th.get(&i).cloned();
    let mu = |j: u64| memories(c, sl, sr, j);
    let su = |t: &P| subst(&thf, &mu, t);
    let eq = |a: &P, b: &P| eq_under(dec, 4, p, a, b);
    let short = |t: &P| {
        let s = format!("{t:?}");
        if s.len() > 300 {
            format!("{}…", &s[..300])
        } else {
            s
        }
    };
    if let Some(v) = c.vars.iter().find(|v| !th.get(v).is_some_and(is_wt)) {
        return format!("variable {v} not pinned (or not a word)");
    }
    if !matches!(&*cut_base(c, sl, sr), Tm::Mvar(_) | Tm::St(..)) {
        return "the memory base is not a store chain".into();
    }
    for (side, regs, st) in [("L", &c.regs_l, sl), ("R", &c.regs_r, sr)] {
        if let Some(q) = regs.iter().find(|q| !eq(&su(&q.1), &st.get(q.0))) {
            return format!(
                "{side} register {}: cut {} vs path {}",
                q.0,
                short(&su(&q.1)),
                short(&st.get(q.0))
            );
        }
    }
    if !mem_eq(isa_l, &eq, None, &su(&cut_mem(&c.slots_l, c.mem)), &sl.mem) {
        return "L memory".into();
    }
    if !mem_eq(isa_r, &eq, None, &su(&cut_mem(&c.slots_r, c.mem)), &sr.mem) {
        return "R memory".into();
    }
    if std::env::var_os("REL_EXPLAIN_SKIP_FACTS").is_some() {
        // the facts by SMT directly (what the goals' `bv_decide` proofs would establish)
        for (i, f) in c.facts.iter().enumerate() {
            let mut q = p.to_vec();
            q.push((su(f), false));
            if !crate::smt::tm::refutes_full(&q) {
                if let Some(d) = std::env::var_os("REL_EXPLAIN_DUMP") {
                    let _ = std::fs::write(d, crate::smt::tm::script(&q));
                }
                return format!("fact {i} not proved by SMT either");
            }
        }
        return "accepted (facts by SMT)".into();
    }
    match c
        .facts
        .iter()
        .position(|f| dec.dec(p, &norm(&simp_p(dec, p, &su(f)))) != Some(true))
    {
        Some(i) => format!(
            "fact {i} not decided true: {}",
            tm_lean(&norm(&simp_p(dec, p, &su(&c.facts[i]))))
        ),
        None => "accepted".into(),
    }
}

impl Pair<'_> {
    /// `checkPair` with the default checks (results, kept registers, memory outside the zone).
    pub fn check_pair(&self, dec: &Dec, x: &Cert, sl: &Side, sr: &Side, p: &Path) -> bool {
        self.check_pair_d(dec, x, sl, sr, p, CALL_DEPTH)
    }

    /// Lean `callNext`: two ends at the same listed callee entry, agreeing on the registers it
    /// reads and on the memory, with literal return addresses: the two sides after the calls; or
    /// why not.
    pub fn call_next(
        &self,
        dec: &Dec,
        x: &Cert,
        sl: &Side,
        sr: &Side,
        p: &Path,
    ) -> Result<(Side, Side), String> {
        let (Some(a), Some(b)) = (sl.pc, sr.pc) else {
            return Err("not a call".into());
        };
        let (ra, sp, keep) = (self.l.ra(), self.l.sp(), self.l.keep());
        let (Tm::Lit(rl), Tm::Lit(rr)) = (&*sl.get(ra), &*sr.get(ra)) else {
            return Err("return addresses not literals".into());
        };
        if a != b || !x.is_callee(a) {
            return Err("not the same listed callee".into());
        }
        let eq = |u: &P, v: &P| eq_under(dec, 4, p, u, v);
        let bad: Vec<usize> = (0..32)
            .filter(|&r| r != ra && x.call_in(&keep, ra, sp, a, r) && !eq(&sl.get(r), &sr.get(r)))
            .collect();
        let mem = mem_eq(self.l, &eq, None, &sl.mem, &sr.mem);
        if !bad.is_empty() || !mem {
            return Err(format!(
                "call of {a:#x}: differing registers {bad:?}; memory equal: {mem}"
            ));
        }
        // fresh variables above every variable of the two sides and the path
        let base = FRESH.fetch_add(1 << 12, std::sync::atomic::Ordering::Relaxed);
        let after = |s: &Side, own: u64, ret: u64| -> Side {
            let k = x.frames.iter().find(|f| f.0 == ret).map(|f| f.1);
            let n = s.regs.len();
            let regs: Vec<P> = (0..n)
                .map(|r| {
                    if r < 32 && k.is_some() && keep.contains(&r) {
                        s.get(r)
                    } else if r < 32 && r != ra && x.call_shared(a, r) {
                        var(base + 2 * r as u64)
                    } else {
                        var(base + 2 * r as u64 + own)
                    }
                })
                .collect();
            // the caller's frame words, read under the path, over the unknown memory (Lean
            // `frameMem` with `resolveP`)
            let spv = s.get(sp);
            let mut m = mvar(base);
            for i in 0..k.unwrap_or(0) / 8 {
                let at = rop(ROp::Add, &spv, &lit(8 * i));
                m = st(8, &m, &at, &resolve_p(dec, p, LdOp::Ld, &s.mem, &at));
            }
            Side {
                pc: Some(ret),
                regs,
                tags: vec![None; n],
                mem: m,
            }
        };
        Ok((after(sl, 0, *rl), after(sr, 1, *rr)))
    }

    fn check_pair_d(&self, dec: &Dec, x: &Cert, sl: &Side, sr: &Side, p: &Path, d: usize) -> bool {
        if d > 0
            && let Ok((a, b)) = self.call_next(dec, x, sl, sr, p)
            && let Some(es) = self.seg_ends(dec, x, &a, &b, p, true, true)
            && es
                .iter()
                .all(|(u, v, q)| self.check_pair_d(dec, x, u, v, q, d - 1))
        {
            return true;
        }
        let final_ = || {
            let eq = |a: &P, b: &P| eq_under(dec, 4, p, a, b);
            x.outs
                .iter()
                .chain(self.l.keep().iter())
                .all(|&r| eq(&sl.get(r), &sr.get(r)))
                && mem_eq(self.l, &eq, Some(x.zone), &sl.mem, &sr.mem)
        };
        match (sl.pc, sr.pc) {
            (None, None) => final_(),
            (Some(a), Some(b)) => match x.cuts.iter().find(|c| c.pc_l == a && c.pc_r == b) {
                Some(c) => check_cut(self.l, self.r, dec, c, sl, sr, p),
                // two ends at the same exit address: compared like two returns
                None => a == b && x.exits.contains(&a) && !x.is_callee(a) && final_(),
            },
            _ => false,
        }
    }

    /// One segment: every left path, then every right path under its conditions.
    pub fn check_seg(&self, dec: &Dec, x: &Cert, sl: &Side, sr: &Side, p: &Path) -> bool {
        match self.seg_ends(dec, x, sl, sr, p, true, true) {
            None => false,
            Some(es) => es.iter().all(|(a, b, q)| self.check_pair(dec, x, a, b, q)),
        }
    }

    /// The check (Lean `checkWith`): every cut well formed, the entry segment, every cut's.
    pub fn check(&self, dec: &Dec, x: &Cert) -> bool {
        x.cuts.iter().all(wf)
            && self
                .starts(x)
                .iter()
                .all(|(sl, sr, p, _)| self.check_seg(dec, x, sl, sr, p))
            && x.exits
                .iter()
                .all(|&a| !self.l.in_dom(a) && !self.r.in_dom(a))
    }

    /// Every segment's first failing pair of path ends, in words (`REL_EXPLAIN_ALL`).
    pub fn explain_all(&self, dec: &Dec, x: &Cert) -> Vec<String> {
        let mut out = Vec::new();
        // `REL_EXPLAIN_SEG=I,J`: only those cuts' segments
        let only: Option<Vec<usize>> = std::env::var("REL_EXPLAIN_SEG")
            .ok()
            .map(|v| v.split(',').filter_map(|t| t.trim().parse().ok()).collect());
        for (sl, sr, p, i) in self.starts(x) {
            if let Some(o) = &only
                && !o.contains(&i)
            {
                continue;
            }
            let nm = if i == usize::MAX {
                "entry".to_string()
            } else {
                x.cuts
                    .get(i)
                    .map_or(format!("cut {i}"), |c| format!("cut {i} {:#x}", c.pc_l))
            };
            let t = std::time::Instant::now();
            let w = self.explain_from(dec, x, &nm, &sl, &sr, &p);
            eprintln!(
                "rust seg {nm}: {} ({:.1} s)",
                w.as_deref().unwrap_or("ok"),
                t.elapsed().as_secs_f64()
            );
            out.extend(w);
        }
        out
    }

    /// The first failing pair of path ends, in words (for reports).
    pub fn explain(&self, dec: &Dec, x: &Cert) -> Option<String> {
        let mut firsts: Vec<String> = Vec::new();
        for (sl, sr, p, i) in self.starts(x) {
            let nm = if i == usize::MAX {
                "entry".to_string()
            } else {
                // (named by its left address, as Lean's `checkWithR`)
                x.cuts
                    .get(i)
                    .map_or(format!("cut {i}"), |c| format!("cut {:#x}", c.pc_l))
            };
            // `REL_EXPLAIN_ALL`: every segment's first failure (on stderr), not only the first one
            if let Some(w) = self.explain_from(dec, x, &nm, &sl, &sr, &p) {
                if std::env::var_os("REL_EXPLAIN_ALL").is_none() {
                    return Some(w);
                }
                eprintln!("rust explain segment: {w}");
                firsts.push(w);
            }
        }
        firsts.into_iter().next()
    }

    /// The first failing pair of path ends of the segment from `sl`, `sr`, in words.
    pub fn explain_from(
        &self,
        dec: &Dec,
        x: &Cert,
        nm: &str,
        sl: &Side,
        sr: &Side,
        p: &Path,
    ) -> Option<String> {
        match self.seg_ends(dec, x, sl, sr, p, true, true) {
            None => Some(format!("{nm}: exploration failed")),
            Some(es) => {
                for (a, b, q) in es {
                    if !self.check_pair(dec, x, &a, &b, &q) {
                        if let (Some(pa), Some(pb)) = (a.pc, b.pc)
                            && pa == pb
                            && x.is_callee(pa)
                        {
                            // a call: why it does not continue, or the continuation's failure
                            match self.call_next(dec, x, &a, &b, &q) {
                                Err(e) => return Some(format!("{nm}: {e}")),
                                Ok((u, v)) => {
                                    let nm2 = format!("{nm} > after call of {pa:#x}");
                                    if let Some(w) = self.explain_from(dec, x, &nm2, &u, &v, &q) {
                                        return Some(w);
                                    }
                                    continue;
                                }
                            }
                        }
                        let part = match (a.pc, b.pc) {
                            (Some(pa), Some(pb)) => x
                                .cuts
                                .iter()
                                .find(|c| c.pc_l == pa && c.pc_r == pb)
                                .map(|c| cut_why(self.l, self.r, dec, c, &a, &b, &q))
                                .unwrap_or_else(|| "no cut at this pair".into()),
                            _ => "the exit".into(),
                        };
                        if part.starts_with("accepted") {
                            continue;
                        }
                        return Some(format!(
                            "{nm}: left end {:?}, right end {:?}: {part}",
                            a.pc.map(|v| format!("{v:#x}")),
                            b.pc.map(|v| format!("{v:#x}"))
                        ));
                    }
                }
                None
            }
        }
    }
}

/// `Cut.wf`.
fn wf(c: &Cut) -> bool {
    c.vars.iter().all(|&v| v >= 32)
        && c.regs_l.iter().all(|q| no_hv(&q.1))
        && c.regs_r.iter().all(|q| no_hv(&q.1))
        && c.facts.iter().all(no_hv)
        && no_hv(&cut_mem(&c.slots_l, c.mem))
        && no_hv(&cut_mem(&c.slots_r, c.mem))
}

#[allow(dead_code)]
fn _unused(c: &P) -> P {
    nf_not(c)
}

#[cfg(test)]
mod sep_tests {
    use super::*;

    /// The private frame's fact with sp written as `sp - 96` covers a slot load at `sp + (-96)`
    /// past a 4-byte store through a heap pointer.
    #[test]
    fn sep_covers_sub_form() {
        let sp = rop(ROp::Sub, &var(31), &lit(0x60));
        let a = var(416);
        let fact = crate::isa::aarch64::search::disj_t(&a, 4, &sp, 0x60);
        let load = rop(ROp::Add, &var(31), &lit(0u64.wrapping_sub(96)));
        assert!(sep_of(&fact).is_some(), "shape");
        assert!(sep_region(&load, 8, &sp, 0x60), "load region");
        assert!(sep_region(&a, 4, &a, 4), "store region");
        assert!(sep_covers(&[(fact, true)], &load, 8, &a, 4));
    }
}
