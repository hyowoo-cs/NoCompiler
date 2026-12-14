//! Indirect jumps split by value and reads of a table the path gives (Lean
//! `Rel/Symbolic/Jump.lean`, the same definitions: the search proposes what the Lean check takes).

use super::Side;
use crate::symbolic::arithmetic::norm::norm;
use crate::symbolic::term::*;

/// `replaceTm`: every occurrence of `u` replaced by `v`.
pub(crate) fn replace_tm(u: &P, v: &P, t: &P) -> P {
    if t == u {
        return v.clone();
    }
    let r = |x: &P| replace_tm(u, v, x);
    match &**t {
        Tm::Rop(o, a, b) => mk(Tm::Rop(*o, r(a), r(b))),
        Tm::Rwop(o, a, b) => mk(Tm::Rwop(*o, r(a), r(b))),
        Tm::Uop(o, a) => mk(Tm::Uop(*o, r(a))),
        Tm::Sh(o, a, n) => mk(Tm::Sh(*o, r(a), *n)),
        Tm::Shw(o, a, n) => mk(Tm::Shw(*o, r(a), *n)),
        Tm::Ld(o, m, a) => mk(Tm::Ld(*o, r(m), r(a))),
        Tm::B2w(c) => mk(Tm::B2w(r(c))),
        Tm::Br(o, a, b) => mk(Tm::Br(*o, r(a), r(b))),
        Tm::Bnot(c) => mk(Tm::Bnot(r(c))),
        Tm::Ite(c, a, b) => mk(Tm::Ite(r(c), r(a), r(b))),
        Tm::St(w, m, a, x) => mk(Tm::St(*w, r(m), r(a), r(x))),
        Tm::Uf(f, a, b, c) => mk(Tm::Uf(*f, r(a), r(b), r(c))),
        _ => t.clone(),
    }
}

/// `eqLits`: the comparisons `a == k` with a constant `k`, either order.
pub(crate) fn eq_lits(t: &P) -> Vec<(P, u64)> {
    match &**t {
        // the normal form of `a == k`: `a + c == 0`, `k = -c`
        Tm::Br(BrOp::Beq, s, z) if z.as_lit() == Some(0) && add_lit(s).is_some() => {
            let (a, c) = add_lit(s).unwrap_or_else(|| unreachable!());
            let mut out = vec![(a.clone(), 0u64.wrapping_sub(c))];
            out.extend(eq_lits(&a));
            out
        }
        Tm::Br(BrOp::Beq, a, k) if k.as_lit().is_some() => {
            let mut out = vec![(a.clone(), k.as_lit().unwrap_or(0))];
            out.extend(eq_lits(a));
            out
        }
        Tm::Br(BrOp::Beq, k, a) if k.as_lit().is_some() => {
            let mut out = vec![(a.clone(), k.as_lit().unwrap_or(0))];
            out.extend(eq_lits(a));
            out
        }
        Tm::Rop(_, a, b) | Tm::Rwop(_, a, b) | Tm::Br(_, a, b) | Tm::Ld(_, a, b) => {
            let mut out = eq_lits(a);
            out.extend(eq_lits(b));
            out
        }
        Tm::Uop(_, a) | Tm::Sh(_, a, _) | Tm::Shw(_, a, _) | Tm::B2w(a) | Tm::Bnot(a) => eq_lits(a),
        Tm::St(_, m, a, x) | Tm::Ite(m, a, x) | Tm::Uf(_, m, a, x) => {
            let mut out = eq_lits(m);
            out.extend(eq_lits(a));
            out.extend(eq_lits(x));
            out
        }
        _ => vec![],
    }
}

/// `dropEqs`: every comparison of `u` with a constant in `ks` replaced by `false`.
fn drop_eqs(u: &P, ks: &[u64], t: &P) -> P {
    ks.iter().fold(t.clone(), |t, &k| {
        let t = replace_tm(&br(BrOp::Beq, u, &lit(k)), &blit(false), &t);
        let t = replace_tm(&br(BrOp::Beq, &lit(k), u), &blit(false), &t);
        let s = rop(ROp::Add, u, &lit(0u64.wrapping_sub(k)));
        replace_tm(&br(BrOp::Beq, &s, &lit(0)), &blit(false), &t)
    })
}

/// `a + c` with a literal `c`: `(a, c)`.
fn add_lit(t: &P) -> Option<(P, u64)> {
    match &**t {
        Tm::Rop(ROp::Add, a, c) => Some((a.clone(), c.as_lit()?)),
        _ => None,
    }
}

/// `noneOf`: `u` is none of `ks`.
pub(crate) fn none_of(u: &P, ks: &[u64]) -> P {
    match ks.split_first() {
        None => blit(true),
        Some((&k, rest)) => mk(Tm::Ite(
            br(BrOp::Beq, u, &lit(k)),
            blit(false),
            none_of(u, rest),
        )),
    }
}

/// `jumpLeaf`.
fn jump_leaf(s: &Side, c: P, e: &P) -> Option<(P, Side)> {
    let w = norm(e).as_lit()?;
    let mut s2 = s.clone();
    s2.pc = Some(w);
    Some((norm(&c), s2))
}

/// `jumpCases`: a target split by value, one case per constant the target compares one term
/// with, and the rest; `None` unless every case's target normalises to a literal.
pub(crate) fn jump_cases(t: &P, s: &Side) -> Option<Vec<(P, Side)>> {
    if let Some(w) = t.as_lit() {
        let mut s2 = s.clone();
        s2.pc = Some(w);
        return Some(vec![(blit(true), s2)]);
    }
    let lits = eq_lits(t);
    let (u, _) = lits.first()?.clone();
    if !u.is_w() {
        return None;
    }
    let mut ks: Vec<u64> = Vec::new();
    for (a, k) in &lits {
        if *a == u && !ks.contains(k) {
            ks.push(*k);
        }
    }
    let mut out = Vec::new();
    for &k in &ks {
        out.push(jump_leaf(
            s,
            br(BrOp::Beq, &u, &lit(k)),
            &replace_tm(&u, &lit(k), t),
        )?);
    }
    out.push(jump_leaf(s, rest_of(&u, &ks), &drop_eqs(&u, &ks, t))?);
    Some(out)
}

/// `restOf`: the last case's condition, `u` none of `ks`; for a `full` range the one comparison
/// `u - b > n - 1`; with step `w` (2, 4 or 8) that or `u - b` not a multiple of `w`.
fn rest_of(u: &P, ks: &[u64]) -> P {
    let Some(&b) = ks.iter().min() else {
        return none_of(u, ks);
    };
    let n = ks.len() as u64;
    let d = rop(ROp::Sub, u, &lit(b));
    if full(1, ks) {
        return br(BrOp::Bltu, &lit(n - 1), &d);
    }
    match [2u64, 4, 8].into_iter().find(|&w| full(w, ks)) {
        Some(w) => mk(Tm::Ite(
            br(BrOp::Bltu, &lit((n - 1) * w), &d),
            mk(Tm::Blit(true)),
            mk(Tm::Bnot(br(
                BrOp::Beq,
                &rop(ROp::And, &d, &lit(w - 1)),
                &lit(0),
            ))),
        )),
        None => none_of(u, ks),
    }
}

/// `factOf`: a fact `ld op m (lit x) == lit v` (either order) as `(x, v)`.
fn fact_of(op: LdOp, m: &P, q: &(P, bool)) -> Option<(u64, u64)> {
    if !q.1 {
        return None;
    }
    let Tm::Br(BrOp::Beq, l, r) = &*q.0 else {
        return None;
    };
    let read = |t: &P| match &**t {
        Tm::Ld(o, m2, a) if *o == op && m2 == m => a.as_lit(),
        _ => None,
    };
    match (read(l), r.as_lit()) {
        (Some(x), Some(v)) => Some((x, v)),
        _ => match (l.as_lit(), read(r)) {
            (Some(v), Some(x)) => Some((x, v)),
            // the normal form of `ld == v`: `ld + c == 0`, `c = -v`
            _ => match (&**l, r.as_lit()) {
                (Tm::Rop(ROp::Add, a, c), Some(0)) => match (read(a), c.as_lit()) {
                    (Some(x), Some(c)) => Some((x, 0u64.wrapping_sub(c))),
                    _ => None,
                },
                _ => None,
            },
        },
    }
}

/// `tableFacts`.
fn table_facts(p: &[(P, bool)], op: LdOp, m: &P) -> Vec<(u64, u64)> {
    p.iter().filter_map(|q| fact_of(op, m, q)).collect()
}

/// `tableIte`: `ite (a == x₀) v₀ (… vₙ₋₁)`.
fn table_ite(a: &P, e: &[(u64, u64)]) -> P {
    match e.split_first() {
        None => lit(0),
        Some((&(x, v), rest)) => mk(Tm::Ite(
            br(BrOp::Beq, a, &lit(x)),
            lit(v),
            table_ite(a, rest),
        )),
    }
}

/// `tableLd`: a read of a table the path gives, when the path shows the address is one of its
/// entries.
pub(crate) fn table_ld(dec: &super::Dec, p: &[(P, bool)], op: LdOp, m: &P, a: &P) -> Option<P> {
    let e = table_facts(p, op, m);
    if e.is_empty() {
        return None;
    }
    let xs: Vec<u64> = e.iter().map(|x| x.0).collect();
    (dec.dec(p, &none_of(a, &xs)) == Some(false)).then(|| table_ite(a, &e))
}

/// `tableLdF`: `tableLd` with the table's facts `fs` apart from the path `p` the bound is decided
/// under.
pub(crate) fn table_ld_f(
    dec: &super::Dec,
    p: &[(P, bool)],
    fs: &[(P, bool)],
    op: LdOp,
    m: &P,
    a: &P,
) -> Option<P> {
    let e = table_facts(fs, op, m);
    if e.is_empty() {
        return None;
    }
    let xs: Vec<u64> = e.iter().map(|x| x.0).collect();
    // a full table by `covers` alone; else `noneOf`
    let ok = if full(op.width(), &xs) {
        covers(dec, p, a, op.width(), &xs)
    } else {
        dec.dec(p, &norm(&none_of(a, &xs))) == Some(false)
    };
    ok.then(|| table_ite(a, &e))
}

/// `full`: the entries are `b + i·w` for every `i < n` (`b` the smallest, `n` the count, `w` a
/// power of two up to 8).
fn full(w: u64, xs: &[u64]) -> bool {
    let Some(&b) = xs.iter().min() else {
        return false;
    };
    let n = xs.len() as u64;
    [1, 2, 4, 8].contains(&w)
        && (n - 1).checked_mul(w).is_some()
        && (0..n).all(|i| xs.contains(&b.wrapping_add(i * w)))
}

/// `covers` (for a `full` table): the path bounds `a - b` by `(n - 1)·w` and makes it a multiple
/// of `w`.
fn covers(dec: &super::Dec, p: &[(P, bool)], a: &P, w: u64, xs: &[u64]) -> bool {
    let Some(&b) = xs.iter().min() else {
        return false;
    };
    let hi = (xs.len() as u64 - 1) * w;
    let d = rop(ROp::Sub, a, &lit(b));
    dec.dec(p, &norm(&br(BrOp::Bltu, &lit(hi), &d))) == Some(false)
        && (w == 1
            || dec.dec(
                p,
                &norm(&br(BrOp::Beq, &rop(ROp::And, &d, &lit(w - 1)), &lit(0))),
            ) == Some(true))
}

/// `isTabIte`: the shape of a resolved table read.
pub(crate) fn is_tab_ite(t: &P) -> bool {
    matches!(&**t, Tm::Ite(c, v, _) if matches!(&**v, Tm::Lit(_))
        && matches!(&**c, Tm::Br(BrOp::Beq, _, k) if matches!(&**k, Tm::Lit(_))))
}

/// `roFacts`: the read-only facts `ld o (mvar _) (lit x) == lit v` of `pre`, about the memory `m`.
pub(crate) fn ro_facts(pre: &[P], m: &P) -> Vec<(P, bool)> {
    pre.iter()
        .filter_map(|f| match &**f {
            Tm::Br(BrOp::Beq, l, v) if matches!(&**v, Tm::Lit(_)) => match &**l {
                Tm::Ld(o, m0, x) if matches!(&**m0, Tm::Mvar(_)) && matches!(&**x, Tm::Lit(_)) => {
                    Some((br(BrOp::Beq, &super::ld(*o, m, x), v), true))
                }
                _ => None,
            },
            _ => None,
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::search::{Path, ld};

    fn side() -> Side {
        Side {
            pc: Some(0),
            regs: vec![],
            tags: vec![],
            mem: mk(Tm::Mvar(0)),
        }
    }

    #[test]
    fn cases_of_a_table_target() {
        // pc = 0x100 + 4 * ite(x0 == 0, 1, ite(x0 == 1, 3, 2))
        let u = mk(Tm::Var(0));
        let t = rop(
            ROp::Add,
            &lit(0x100),
            &sh(
                ShOp::Slli,
                &mk(Tm::Ite(
                    br(BrOp::Beq, &u, &lit(0)),
                    lit(1),
                    mk(Tm::Ite(br(BrOp::Beq, &u, &lit(1)), lit(3), lit(2))),
                )),
                2,
            ),
        );
        let cs = jump_cases(&t, &side()).expect("cases");
        let pcs: Vec<u64> = cs.iter().map(|c| c.1.pc.unwrap()).collect();
        assert_eq!(pcs, vec![0x104, 0x10c, 0x108]);
        assert!(jump_cases(&mk(Tm::Var(1)), &side()).is_none());
        assert_eq!(jump_cases(&lit(0x40), &side()).unwrap()[0].1.pc, Some(0x40));
    }

    #[test]
    fn cases_of_a_normalised_target() {
        // ite(u == 0, 0x10, ite(u + (-1) == 0, 0x20, 0x30)), u = x0 & 0xffffffff
        let u = rop(ROp::And, &mk(Tm::Var(0)), &lit(0xffff_ffff));
        let c1 = br(
            BrOp::Beq,
            &rop(ROp::Add, &u, &lit(1u64.wrapping_neg())),
            &lit(0),
        );
        let t = mk(Tm::Ite(
            br(BrOp::Beq, &u, &lit(0)),
            lit(0x10),
            mk(Tm::Ite(c1, lit(0x20), lit(0x30))),
        ));
        let bs = jump_cases(&t, &side()).expect("split");
        let pcs: Vec<_> = bs.iter().map(|(_, s)| s.pc).collect();
        assert_eq!(pcs, vec![Some(0x10), Some(0x20), Some(0x30)]);
    }

    #[test]
    fn facts_of_a_table() {
        let m = mk(Tm::Mvar(0));
        let p: Path = vec![
            (br(BrOp::Beq, &ld(LdOp::Lbu, &m, &lit(0x10)), &lit(7)), true),
            (br(BrOp::Beq, &lit(9), &ld(LdOp::Lbu, &m, &lit(0x11))), true),
            (br(BrOp::Beq, &ld(LdOp::Lhu, &m, &lit(0x12)), &lit(1)), true),
            (
                br(BrOp::Beq, &ld(LdOp::Lbu, &m, &lit(0x13)), &lit(1)),
                false,
            ),
            (
                br(
                    BrOp::Beq,
                    &rop(
                        ROp::Add,
                        &ld(LdOp::Lbu, &m, &lit(0x14)),
                        &lit(2u64.wrapping_neg()),
                    ),
                    &lit(0),
                ),
                true,
            ),
        ];
        assert_eq!(
            table_facts(&p, LdOp::Lbu, &m),
            vec![(0x10, 7), (0x11, 9), (0x14, 2)]
        );
        assert_eq!(
            table_ite(&mk(Tm::Var(0)), &[(0x10, 7), (0x11, 9)]),
            mk(Tm::Ite(
                br(BrOp::Beq, &mk(Tm::Var(0)), &lit(0x10)),
                lit(7),
                mk(Tm::Ite(
                    br(BrOp::Beq, &mk(Tm::Var(0)), &lit(0x11)),
                    lit(9),
                    lit(0)
                ))
            ))
        );
    }
}
