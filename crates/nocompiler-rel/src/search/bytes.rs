//! Lean `decBytes` (`Rel/Symbolic/Bytes.lean`): a condition over at most two one-byte loads,
//! decided by every value of the bytes on the path's literals that are closed once the loads
//! are replaced.

use super::*;

#[derive(Clone, Copy, PartialEq)]
enum Val {
    W(u64),
    B(bool),
}

/// Lean `Bytes.byteLds`.
fn byte_lds(t: &P, out: &mut Vec<P>) {
    match &**t {
        Tm::Ld(LdOp::Lbu, _, _) => {
            if !out.iter().any(|x| **x == **t) {
                out.push(t.clone())
            }
        }
        Tm::Rop(_, a, b) | Tm::Rwop(_, a, b) | Tm::Br(_, a, b) => {
            byte_lds(a, out);
            byte_lds(b, out);
        }
        Tm::Uop(_, a) | Tm::Sh(_, a, _) | Tm::Shw(_, a, _) | Tm::B2w(a) | Tm::Bnot(a) => {
            byte_lds(a, out)
        }
        Tm::Ite(c, a, b) => {
            byte_lds(c, out);
            byte_lds(a, out);
            byte_lds(b, out);
        }
        _ => {}
    }
}

/// The value of `t` with the loads `xs` at `vs` (Lean `substAll` then `closed` and evaluation);
/// `None` when not closed.
fn eval(t: &P, xs: &[P], vs: &[u64]) -> Option<Val> {
    if let Some(i) = xs.iter().position(|x| **x == **t) {
        return Some(Val::W(vs[i]));
    }
    let w = |a: &P| match eval(a, xs, vs)? {
        Val::W(x) => Some(x),
        Val::B(_) => Some(0),
    };
    let b = |a: &P| match eval(a, xs, vs)? {
        Val::B(x) => Some(x),
        Val::W(_) => Some(false),
    };
    Some(match &**t {
        Tm::Lit(x) => Val::W(*x),
        Tm::Blit(x) => Val::B(*x),
        Tm::Rop(o, a, c) => Val::W(eval_r(*o, w(a)?, w(c)?)),
        Tm::Rwop(o, a, c) => Val::W(eval_rw(*o, w(a)?, w(c)?)),
        Tm::Uop(o, a) => Val::W(eval_u(*o, w(a)?)),
        Tm::Sh(o, a, n) => Val::W(eval_sh(*o, w(a)?, *n)),
        Tm::Shw(o, a, n) => Val::W(eval_shw(*o, w(a)?, *n)),
        Tm::B2w(c) => Val::W(b(c)? as u64),
        Tm::Br(o, a, c) => Val::B(eval_br(*o, w(a)?, w(c)?)),
        Tm::Bnot(c) => Val::B(!b(c)?),
        Tm::Ite(c, a, e) => {
            // Lean `closed`: all three closed
            let (vc, va, ve) = (b(c)?, eval(a, xs, vs)?, eval(e, xs, vs)?);
            if vc { va } else { ve }
        }
        _ => return None,
    })
}

/// Lean `Bytes.refutes`.
fn refutes(xs: &[P], l: &[(P, bool)]) -> bool {
    let zero = vec![0u64; xs.len()];
    let l1: Vec<&(P, bool)> = l
        .iter()
        .filter(|q| eval(&q.0, xs, &zero).is_some())
        .collect();
    if l1.is_empty() {
        return false;
    }
    let n = 256u64.pow(xs.len() as u32);
    (0..n).all(|k| {
        let vs: Vec<u64> = (0..xs.len()).map(|i| (k >> (8 * i)) & 0xff).collect();
        l1.iter().any(|q| match eval(&q.0, xs, &vs) {
            // Lean `V.B`: a word is `false`
            Some(Val::B(x)) => x != q.1,
            Some(Val::W(_)) => q.1,
            None => false,
        })
    })
}

/// Lean `decBytes`'s enumeration (the inner decision already returned `None`).
pub(crate) fn dec_bytes(dec: &Dec, p: &[(P, bool)], c: &P) -> Option<bool> {
    let mut xs = Vec::new();
    byte_lds(c, &mut xs);
    if xs.is_empty() || xs.len() > 2 {
        return None;
    }
    // Lean `Bytes.canonPath`
    let cands: Vec<P> = xs
        .iter()
        .filter_map(|x| match &**x {
            Tm::Ld(_, _, a) => Some(a.clone()),
            _ => None,
        })
        .collect();
    let pv: Path = p.to_vec();
    let p2: Path = p
        .iter()
        .map(|(t, b)| (super::reorder::canon(dec, &pv, &cands, t), *b))
        .collect();
    let with = |v: bool| {
        let mut l = vec![(c.clone(), v)];
        l.extend(p2.iter().cloned());
        l
    };
    if refutes(&xs, &with(false)) {
        Some(true)
    } else if refutes(&xs, &with(true)) {
        Some(false)
    } else {
        None
    }
}
