//! Lean's refutation queries of a list of literals (Rel/Symbolic/Arithmetic/Decide.lean:
//! `tables`, `encF`, `exts`, `refuteQuery`; the extended `tablesX`, `extsX`, `zeroLit`,
//! `refuteQueryX`).

use super::norm::lin;
use crate::symbolic::term::*;
use nocompiler_logic::integer::constraint::*;
use nocompiler_logic::integer::expression::IExpr;
use num_bigint::BigInt;
use std::collections::HashSet;
use std::rc::Rc;

fn pow2(n: u64) -> BigInt {
    BigInt::from(1) << n
}
fn two64() -> BigInt {
    pow2(64)
}

/// `List.eraseDups`: first occurrences, in order.
fn erase_dups(xs: Vec<P>) -> Vec<P> {
    let mut seen = HashSet::new();
    xs.into_iter()
        .filter(|x| seen.insert(Rc::as_ptr(x)))
        .collect()
}

fn idx_of(xs: &[P], t: &P) -> Option<usize> {
    xs.iter().position(|x| Rc::ptr_eq(x, t))
}

fn ops_t(t: &P) -> Vec<P> {
    match &**t {
        Tm::Br(_, x, y) => vec![x.clone(), y.clone()],
        Tm::Ite(c, a, d) if matches!(&**a, Tm::Blit(_)) => {
            let mut v = ops_t(c);
            v.extend(ops_t(d));
            v
        }
        Tm::Bnot(c) => ops_t(c),
        _ => vec![],
    }
}

fn atoms_of(t: &P) -> Vec<P> {
    lin(t).ts.into_iter().map(|(_, a)| a).collect()
}

/// `encE`: a word term as an integer expression over the atom table.
fn enc_e(a: &[P], t: &P) -> Option<IExpr> {
    let l = lin(t);
    let mut ts = Vec::new();
    for (k, x) in &l.ts {
        ts.push((BigInt::from(*k as i64), idx_of(a, x)?));
    }
    Some(IExpr {
        c: BigInt::from(l.c as i64),
        ts,
    })
}

pub struct Tables {
    a: Vec<P>,
    t: Vec<P>,
}

fn inner(t: &P) -> Vec<P> {
    match &**t {
        Tm::Rwop(RWOp::Addw, u, z) if z.as_lit() == Some(0) => atoms_of(u),
        Tm::Rop(ROp::And, u, m) if m.as_lit().is_some() => atoms_of(u),
        Tm::Rop(ROp::And, m, u) if m.as_lit().is_some() => atoms_of(u),
        _ => vec![],
    }
}

fn close_inner(a0: Vec<P>) -> Vec<P> {
    let extra: Vec<P> = a0.iter().flat_map(inner).collect();
    erase_dups(a0.into_iter().chain(extra).collect())
}

fn tables(l: &[(P, bool)]) -> Tables {
    let t = erase_dups(l.iter().flat_map(|q| ops_t(&q.0)).collect());
    let a0 = erase_dups(t.iter().flat_map(atoms_of).collect());
    let a1 = close_inner(a0);
    Tables {
        a: close_inner(a1),
        t,
    }
}

impl Tables {
    fn base(&self) -> usize {
        self.a.len() + 2 * self.t.len()
    }
    fn y_idx(&self, t: &P) -> Option<usize> {
        idx_of(&self.t, t).map(|j| self.a.len() + 2 * j)
    }
    fn z_idx(&self, t: &P) -> Option<usize> {
        idx_of(&self.t, t).map(|j| self.a.len() + 2 * j + 1)
    }
}

fn v(i: usize) -> IExpr {
    IExpr::var(i)
}
fn c_le(a: IExpr, b: IExpr) -> C {
    le(a, b)
}
fn c_lt(a: IExpr, b: IExpr) -> C {
    le(a.add(&IExpr::lit(1)), b)
}
fn c_dvd(e: IExpr) -> C {
    dvd(two64(), e)
}
fn def_u(e: &IExpr, i: usize) -> C {
    and(
        c_le(IExpr::lit(0), v(i)),
        and(c_le(v(i), IExpr::lit(two64() - 1)), c_dvd(e.sub(&v(i)))),
    )
}
fn def_s(e: &IExpr, i: usize) -> C {
    and(
        c_le(IExpr::lit(-pow2(63)), v(i)),
        and(c_le(v(i), IExpr::lit(pow2(63) - 1)), c_dvd(e.sub(&v(i)))),
    )
}

fn enc_lit(k: &Tables, t: &P, b: bool) -> Vec<C> {
    let Tm::Br(op, x, y) = &**t else {
        return vec![];
    };
    match op {
        BrOp::Beq => match (enc_e(&k.a, x), enc_e(&k.a, y)) {
            (Some(ex), Some(ey)) => {
                let d = c_dvd(ex.sub(&ey));
                vec![if b { d } else { not(d) }]
            }
            _ => vec![],
        },
        BrOp::Bltu | BrOp::Blt => {
            type Idx = fn(&Tables, &P) -> Option<usize>;
            type Def = fn(&IExpr, usize) -> C;
            let (idx, def): (Idx, Def) = if *op == BrOp::Bltu {
                (Tables::y_idx, def_u)
            } else {
                (Tables::z_idx, def_s)
            };
            match (enc_e(&k.a, x), enc_e(&k.a, y), idx(k, x), idx(k, y)) {
                (Some(ex), Some(ey), Some(ix), Some(iy)) => vec![
                    def(&ex, ix),
                    def(&ey, iy),
                    if b {
                        c_lt(v(ix), v(iy))
                    } else {
                        c_le(v(iy), v(ix))
                    },
                ],
                _ => vec![],
            }
        }
        _ => vec![],
    }
}

fn enc_f(k: &Tables, t: &P, b: bool) -> Vec<C> {
    match &**t {
        Tm::Ite(c, a, d) => {
            if matches!(&**a, Tm::Blit(true)) {
                if b {
                    vec![or(all(&enc_f(k, c, true)), all(&enc_f(k, d, true)))]
                } else {
                    let mut x = enc_f(k, c, false);
                    x.extend(enc_f(k, d, false));
                    x
                }
            } else if matches!(&**a, Tm::Blit(false)) {
                // `ite c false d`: `¬c ∧ d` (a value none of a list), its negation `c ∨ ¬d`
                if b {
                    let mut x = enc_f(k, c, false);
                    x.extend(enc_f(k, d, true));
                    x
                } else {
                    vec![or(all(&enc_f(k, c, true)), all(&enc_f(k, d, false)))]
                }
            } else {
                vec![]
            }
        }
        Tm::Bnot(c) => enc_f(k, c, !b),
        _ => enc_lit(k, t, b),
    }
}

fn ranges(k: &Tables) -> Vec<C> {
    (0..k.a.len())
        .map(|j| {
            and(
                c_le(IExpr::lit(0), v(j)),
                c_le(v(j), IExpr::lit(two64() - 1)),
            )
        })
        .collect()
}

fn mask_bits(m: u64) -> Option<u64> {
    (1..33).find(|k| m == (1u64 << k) - 1)
}

fn ext_of(k: &Tables, a: &P, j: usize) -> Vec<C> {
    let w = k.base() + j;
    let mask = |u: &P, m: u64| match (mask_bits(m), enc_e(&k.a, u)) {
        (Some(b), Some(eu)) => vec![
            c_le(v(j), IExpr::lit(pow2(b) - 1)),
            dvd(pow2(b), eu.sub(&v(j))),
        ],
        _ => vec![],
    };
    match &**a {
        Tm::Rwop(RWOp::Addw, u, z) if z.as_lit() == Some(0) => match enc_e(&k.a, u) {
            Some(eu) => vec![
                c_le(IExpr::lit(-pow2(31)), v(w)),
                c_le(v(w), IExpr::lit(pow2(31) - 1)),
                dvd(pow2(32), eu.sub(&v(w))),
                c_dvd(v(j).sub(&v(w))),
            ],
            None => vec![],
        },
        Tm::Rop(ROp::And, u, m) if m.as_lit().is_some() => mask(u, m.as_lit().unwrap_or(0)),
        Tm::Rop(ROp::And, m, u) if m.as_lit().is_some() => mask(u, m.as_lit().unwrap_or(0)),
        _ => vec![],
    }
}

fn exts(k: &Tables) -> Vec<C> {
    k.a.iter()
        .enumerate()
        .flat_map(|(j, a)| ext_of(k, a, j))
        .collect()
}

/// `refuteQuery`: the hypotheses (the goal is `ff`).
pub fn refute_query(l: &[(P, bool)]) -> Vec<C> {
    let k = tables(l);
    let mut h = ranges(&k);
    h.extend(exts(&k));
    for (t, b) in l {
        h.extend(enc_f(&k, t, *b));
    }
    h
}

// ---- the extended query ----

fn i32lo() -> BigInt {
    -pow2(31)
}
fn i32hi() -> BigInt {
    pow2(31) - 1
}

fn w32_op(op: RWOp) -> bool {
    !matches!(
        op,
        RWOp::Adduw | RWOp::Sh1adduw | RWOp::Sh2adduw | RWOp::Sh3adduw
    )
}

fn x_kind(t: &P) -> bool {
    match &**t {
        Tm::Sh(ShOp::Srai, ..) | Tm::Sh(ShOp::Srli, ..) | Tm::Shw(ShWOp::Sraiw, ..) => true,
        Tm::Rop(ROp::Mul, ..) | Tm::Ite(..) | Tm::B2w(_) => true,
        Tm::Shw(ShWOp::Srliw, _, n) => *n > 0,
        Tm::Rwop(op, ..) => w32_op(*op),
        Tm::Rop(ROp::Andn, _, m) => m.as_lit().is_some(),
        _ => false,
    }
}

fn x_ops(t: &P) -> Vec<P> {
    match &**t {
        Tm::Sh(ShOp::Srai, u, _) | Tm::Sh(ShOp::Srli, u, _) => vec![u.clone()],
        Tm::Rop(ROp::Mul, a, b) => vec![a.clone(), b.clone()],
        Tm::Ite(c, ..) | Tm::B2w(c) => ops_t(c),
        _ => vec![],
    }
}

fn sext_of(u: &P) -> P {
    rwop(RWOp::Addw, u, &lit(0))
}
fn low_of(u: &P) -> P {
    rop(ROp::And, u, &lit(0xffff_ffff))
}

fn x_atoms(t: &P) -> Vec<P> {
    match &**t {
        Tm::Shw(ShWOp::Sraiw, u, _) => vec![sext_of(u)],
        Tm::Rwop(RWOp::Sraw, u, k) if k.as_lit().is_some() => vec![sext_of(u)],
        Tm::Shw(ShWOp::Srliw, u, _) => vec![low_of(u)],
        Tm::Rop(ROp::Andn, u, m) if m.as_lit().is_some() => atoms_of(u),
        Tm::Ite(_, a, b) => {
            let mut v = atoms_of(a);
            v.extend(atoms_of(b));
            v
        }
        _ => vec![],
    }
}

fn x_step(k: Tables) -> Tables {
    let t = erase_dups(
        k.t.iter()
            .cloned()
            .chain(k.a.iter().flat_map(x_ops))
            .collect(),
    );
    let a0 = erase_dups(
        k.a.iter()
            .cloned()
            .chain(t.iter().flat_map(atoms_of))
            .chain(k.a.iter().flat_map(x_atoms))
            .collect(),
    );
    Tables {
        a: close_inner(a0),
        t,
    }
}

fn tables_x(l: &[(P, bool)]) -> Tables {
    (0..6).fold(tables(l), |k, _| x_step(k))
}

fn sgn_c(j: usize, w: usize) -> Vec<C> {
    vec![
        c_le(IExpr::lit(-pow2(63)), v(w)),
        c_le(v(w), IExpr::lit(pow2(63) - 1)),
        c_dvd(v(j).sub(&v(w))),
    ]
}

fn div_c(q: usize, x: usize, n: u64) -> Vec<C> {
    let qs = v(q).smul(&pow2(n));
    vec![
        c_le(qs.clone(), v(x)),
        c_le(v(x), qs.add(&IExpr::lit(pow2(n) - 1))),
    ]
}

fn eq_c(a: IExpr, b: IExpr) -> C {
    and(c_le(a.clone(), b.clone()), c_le(b, a))
}

fn mul_c(za: usize, zb: usize, w: usize) -> C {
    let lo = || IExpr::lit(i32lo());
    let hi = || IExpr::lit(i32hi());
    let out = or(
        c_lt(v(za), lo()),
        or(c_lt(hi(), v(za)), or(c_lt(v(zb), lo()), c_lt(hi(), v(zb)))),
    );
    or(
        out,
        or(
            and(
                c_le(IExpr::lit(i32lo() * i32hi()), v(w)),
                c_le(v(w), IExpr::lit(i32lo() * (i32lo() + 1))),
            ),
            and(
                eq_c(v(za), lo()),
                and(eq_c(v(zb), lo()), eq_c(v(w), IExpr::lit(i32lo() * i32lo()))),
            ),
        ),
    )
}

fn x_body(k: &Tables, a: &P, j: usize) -> Vec<C> {
    let w = k.base() + j;
    match &**a {
        Tm::Sh(ShOp::Srai, u, n) => match (enc_e(&k.a, u), k.z_idx(u)) {
            (Some(eu), Some(z)) => {
                let mut r = vec![def_s(&eu, z)];
                r.extend(div_c(w, z, *n));
                r
            }
            _ => vec![],
        },
        Tm::Sh(ShOp::Srli, u, n) => match (enc_e(&k.a, u), k.y_idx(u)) {
            (Some(eu), Some(y)) => {
                let mut r = vec![def_u(&eu, y)];
                r.extend(div_c(j, y, *n));
                r
            }
            _ => vec![],
        },
        Tm::Shw(ShWOp::Sraiw, u, n) => match idx_of(&k.a, &sext_of(u)) {
            Some(i) => div_c(w, k.base() + i, *n),
            None => vec![],
        },
        Tm::Rwop(RWOp::Sraw, u, kk) if kk.as_lit().is_some() => match idx_of(&k.a, &sext_of(u)) {
            Some(i) => div_c(w, k.base() + i, kk.as_lit().unwrap_or(0) % 32),
            None => vec![],
        },
        Tm::Shw(ShWOp::Srliw, u, n) => match idx_of(&k.a, &low_of(u)) {
            Some(i) => {
                if *n > 0 {
                    div_c(w, i, *n)
                } else {
                    vec![]
                }
            }
            None => vec![],
        },
        Tm::Rop(ROp::Mul, x, y) => match (enc_e(&k.a, x), k.z_idx(x), enc_e(&k.a, y), k.z_idx(y)) {
            (Some(ex), Some(zx), Some(ey), Some(zy)) => {
                vec![def_s(&ex, zx), def_s(&ey, zy), mul_c(zx, zy, w)]
            }
            _ => vec![],
        },
        Tm::Rop(ROp::Andn, u, m) if m.as_lit().is_some() => {
            let nm = !m.as_lit().unwrap_or(0);
            if nm == 0 {
                return vec![eq_c(v(j), IExpr::lit(0))];
            }
            match (mask_bits(nm), enc_e(&k.a, u)) {
                (Some(b), Some(eu)) => {
                    vec![
                        c_le(v(j), IExpr::lit(pow2(b) - 1)),
                        dvd(pow2(b), eu.sub(&v(j))),
                    ]
                }
                _ => vec![],
            }
        }
        Tm::Ite(c, x, y) => match (enc_e(&k.a, x), enc_e(&k.a, y)) {
            (Some(ex), Some(ey)) => vec![or(
                and(all(&enc_f(k, c, true)), c_dvd(v(j).sub(&ex))),
                and(all(&enc_f(k, c, false)), c_dvd(v(j).sub(&ey))),
            )],
            _ => vec![],
        },
        Tm::B2w(c) => vec![or(
            and(all(&enc_f(k, c, true)), eq_c(v(j), IExpr::lit(1))),
            and(all(&enc_f(k, c, false)), eq_c(v(j), IExpr::lit(0))),
        )],
        _ => vec![],
    }
}

fn w32_c(a: &P, w: usize) -> Vec<C> {
    let r = || {
        vec![
            c_le(IExpr::lit(i32lo()), v(w)),
            c_le(v(w), IExpr::lit(i32hi())),
        ]
    };
    match &**a {
        Tm::Rwop(op, ..) => {
            if w32_op(*op) {
                r()
            } else {
                vec![]
            }
        }
        Tm::Shw(ShWOp::Sraiw, ..) => r(),
        _ => vec![],
    }
}

fn ext_x(k: &Tables, a: &P, j: usize) -> Vec<C> {
    if !x_kind(a) {
        return vec![];
    }
    let w = k.base() + j;
    let mut r = sgn_c(j, w);
    r.extend(w32_c(a, w));
    r.extend(x_body(k, a, j));
    r
}

fn zero_b(k: &Tables, t: &P) -> Option<C> {
    match &**t {
        Tm::Rop(ROp::Xor, u, w) => match (enc_e(&k.a, u), enc_e(&k.a, w)) {
            (Some(eu), Some(ew)) => Some(c_dvd(eu.sub(&ew))),
            _ => None,
        },
        _ => enc_e(&k.a, t).map(c_dvd),
    }
}

fn zero_c(k: &Tables, n: u32, t: &P) -> Option<C> {
    if n == 0 {
        return zero_b(k, t);
    }
    match &**t {
        Tm::Rop(ROp::Or, u, w) => Some(and(zero_c(k, n - 1, u)?, zero_c(k, n - 1, w)?)),
        _ => zero_b(k, t),
    }
}

fn zero_lit(k: &Tables, q: &(P, bool)) -> Vec<C> {
    let Tm::Br(BrOp::Beq, t, z) = &*q.0 else {
        return vec![];
    };
    if z.as_lit() == Some(0) && matches!(&**t, Tm::Rop(ROp::Or | ROp::Xor, ..)) {
        match zero_c(k, 4, t) {
            Some(c) => vec![if q.1 { c } else { not(c) }],
            None => vec![],
        }
    } else {
        vec![]
    }
}

/// `refuteQueryX`: the hypotheses (the goal is `ff`).
pub fn refute_query_x(l: &[(P, bool)]) -> Vec<C> {
    let k = tables_x(l);
    let mut h = ranges(&k);
    h.extend(exts(&k));
    h.extend(k.a.iter().enumerate().flat_map(|(j, a)| ext_x(&k, a, j)));
    for q in l {
        h.extend(enc_f(&k, &q.0, q.1));
        h.extend(zero_lit(&k, q));
    }
    h
}

// ---- Lean's `refutes` and the relevance of literals (inference's decisions) ----

/// `opsOf` of a literal.
pub(crate) fn ops_of(q: &(P, bool)) -> Vec<P> {
    ops_t(&q.0)
}

/// `needX`: some atom has extended facts.
pub(crate) fn need_x(l: &[(P, bool)]) -> bool {
    tables(l).a.iter().any(x_kind)
}

fn eq_goal(l: &[(P, bool)]) -> bool {
    matches!(l.first().map(|q| &*q.0), Some(Tm::Br(BrOp::Beq, _, _)))
}

fn x_sub(t: &P) -> Vec<P> {
    match &**t {
        Tm::Sh(_, u, _) | Tm::Shw(_, u, _) => atoms_of(u),
        Tm::Rop(_, u, v) | Tm::Rwop(_, u, v) => {
            let mut a = atoms_of(u);
            a.extend(atoms_of(v));
            a
        }
        _ => vec![],
    }
}

fn var_bound(t: &P) -> bool {
    matches!(&**t, Tm::Br(_, a, b)
        if matches!((&**a, &**b), (Tm::Var(_), Tm::Lit(_)) | (Tm::Lit(_), Tm::Var(_))))
}

fn x_goal(l: &[(P, bool)]) -> bool {
    let Some(q) = l.first() else { return false };
    if var_bound(&q.0) {
        return false;
    }
    let x: Vec<P> = tables(l).a.into_iter().filter(x_kind).collect();
    let s: Vec<P> = x.iter().flat_map(x_sub).collect();
    ops_of(q)
        .iter()
        .flat_map(atoms_of)
        .any(|a| x_kind(&a) || s.iter().any(|y| Rc::ptr_eq(y, &a)) || !inner(&a).is_empty())
}

fn decide_q(h: &[C]) -> bool {
    match nocompiler_logic::integer::presburger::branches(h, 256) {
        Some(bs) => nocompiler_logic::integer::certificate::refutes_branches(&bs),
        None => false,
    }
}

/// `refutes`: the literals are contradictory by the Presburger search (Lean's, without SMT).
pub(crate) fn refutes(l: &[(P, bool)]) -> bool {
    decide_q(&refute_query(l))
        || ((eq_goal(l) || x_goal(l)) && need_x(l) && decide_q(&refute_query_x(l)))
}

/// `litAtoms`.
pub(crate) fn lit_atoms(q: &(P, bool)) -> Vec<P> {
    let a: Vec<P> = ops_of(q).iter().flat_map(atoms_of).collect();
    let inn: Vec<P> = a.iter().flat_map(inner).collect();
    a.into_iter().chain(inn).collect()
}

/// `relevant`: the path literals connected to the goal through shared atoms.
pub(crate) fn relevant(p: &[(P, bool)], g: &(P, bool)) -> Vec<(P, bool)> {
    let las: Vec<Vec<P>> = p.iter().map(lit_atoms).collect();
    let mut seen: HashSet<*const Tm> = lit_atoms(g).iter().map(Rc::as_ptr).collect();
    // (`closeAtoms P P.length`: to the fixpoint)
    loop {
        let mut grew = false;
        for la in &las {
            if la.iter().any(|a| seen.contains(&Rc::as_ptr(a))) {
                for a in la {
                    grew |= seen.insert(Rc::as_ptr(a));
                }
            }
        }
        if !grew {
            break;
        }
    }
    p.iter()
        .zip(&las)
        .filter(|(_, la)| la.iter().any(|a| seen.contains(&Rc::as_ptr(a))))
        .map(|(q, _)| q.clone())
        .collect()
}

#[cfg(test)]
mod none_of_tests {
    use super::*;
    use crate::symbolic::arithmetic::norm::norm;

    /// `u <= 3` and `u` none of 0..3 (`ite (u == 0) false (ite (u - 1 == 0) false ...)`, the
    /// normal form after a jump table's bound check) is contradictory.
    #[test]
    fn a_bounded_value_is_one_of_the_list() {
        let u = norm(&rop(ROp::And, &mk(Tm::Var(0)), &lit(0xffff_ffff)));
        let mut none = blit(true);
        for k in (0..4u64).rev() {
            let c = norm(&br(BrOp::Beq, &u, &lit(k)));
            none = mk(Tm::Ite(c, blit(false), none));
        }
        let le3 = (br(BrOp::Bltu, &lit(3), &u), false);
        assert!(refutes(&[(none.clone(), true), le3.clone()]));
        assert!(!refutes(&[(none, false), le3]));
    }
}
