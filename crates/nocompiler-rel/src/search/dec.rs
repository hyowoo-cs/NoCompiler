//! The inference's arithmetic decisions, as Lean's `decArithWith refutes`
//! (Rel/Symbolic/Arithmetic/Decide.lean): the path's literal, its equalities modulo 2^64
//! (`decLin`), one refutation of the goal's negation and one of the goal with the relevant
//! literals, then a case split on shift amounts (`decSplit`), with the `ite`s the path decides
//! fixed first (`itePrep`). Refutations are Lean's Presburger search (`refutes`), so what is
//! decided here is what Lean's own check of the certificate decides.

use super::*;
use crate::symbolic::arithmetic::decide::{need_x, ops_of, relevant};

/// Lean `iteLimit` (Decide.lean): `decArithWith` skips the `ite` preparation past it.
const ITE_LIMIT: usize = 128;

/// `eqsOf`/`neqsOf`.
fn eqs_of(p: &[(P, bool)], pol: bool) -> Vec<LinW> {
    p.iter()
        .filter_map(|(t, b)| match &**t {
            Tm::Br(BrOp::Beq, x, y) if *b == pol => Some(lin(x).sub(&lin(y))),
            _ => None,
        })
        .collect()
}

/// `spans`: `p` is a combination of `es` modulo 2^64 (checked).
fn spans(es: &[LinW], p: &LinW) -> bool {
    let mut atoms: Vec<Option<P>> = vec![None];
    for l in std::iter::once(p).chain(es.iter()) {
        for (_, a) in &l.ts {
            if !atoms
                .iter()
                .any(|x| x.as_ref().is_some_and(|y| Rc::ptr_eq(y, a)))
            {
                atoms.push(Some(a.clone()));
            }
        }
    }
    let rows: Vec<Vec<u64>> = atoms
        .iter()
        .map(|a| {
            let mut r: Vec<u64> = es.iter().map(|e| coeff_of(e, a.as_ref())).collect();
            r.push(coeff_of(p, a.as_ref()));
            r
        })
        .collect();
    let Some(cs) = solve_mod(es.len(), rows) else {
        return false;
    };
    let comb = es
        .iter()
        .zip(&cs)
        .fold(LinW::lit(0), |acc, (e, &k)| acc.add(&e.smul(k)));
    comb.sub(p).constant() == Some(0)
}

/// `decLin`.
fn dec_lin(p: &[(P, bool)], c: &P) -> Option<bool> {
    let (a, pol) = lit_of(c);
    let Tm::Br(BrOp::Beq, x, y) = &*a else {
        return None;
    };
    let d = lin(x).sub(&lin(y));
    let es = eqs_of(p, true);
    if spans(&es, &d) {
        return Some(pol);
    }
    let mut de = vec![d];
    de.extend(es);
    if eqs_of(p, false).iter().any(|n| spans(&de, n)) {
        return Some(!pol);
    }
    None
}

impl Dec {
    /// `decArith1`.
    pub(crate) fn dec1(&self, p: &[(P, bool)], c: &P) -> Option<bool> {
        let key = (
            p.iter()
                .map(|(t, b)| (Rc::as_ptr(t) as usize, *b))
                .collect::<Vec<_>>(),
            Rc::as_ptr(c) as usize,
        );
        if let Some(r) = self.memo1.borrow().get(&key) {
            return *r;
        }
        let r = self.dec1_(p, c);
        self.memo1.borrow_mut().insert(key, r);
        r
    }

    fn dec1_(&self, p: &[(P, bool)], c: &P) -> Option<bool> {
        if let Some(b) = lookup(p, c) {
            return Some(b);
        }
        if let Some(b) = dec_lin(p, c) {
            return Some(b);
        }
        let l = lit_of(c);
        if ops_of(&l).is_empty() {
            return None;
        }
        let r = relevant(p, &l);
        let rs: Vec<Vec<(P, bool)>> = if need_x(std::slice::from_ref(&l)) && r.len() < p.len() {
            vec![r, p.to_vec()]
        } else {
            vec![r]
        };
        let with = |g: (P, bool), r: &Vec<(P, bool)>| {
            let mut q = vec![g];
            q.extend(r.iter().cloned());
            q
        };
        if rs
            .iter()
            .any(|r| self.refutes(&with((l.0.clone(), !l.1), r)))
        {
            return Some(true);
        }
        if rs
            .iter()
            .any(|r| self.refutes(&with((l.0.clone(), l.1), r)))
        {
            return Some(false);
        }
        None
    }

    /// `decArithWith`.
    pub fn dec(&self, p: &[(P, bool)], c: &P) -> Option<bool> {
        let r = self.dec0(p, c);
        if r.is_none() && self.bytes.get() {
            return super::bytes::dec_bytes(self, p, &norm(c));
        }
        r
    }

    fn dec0(&self, p: &[(P, bool)], c: &P) -> Option<bool> {
        self.decs.set(self.decs.get() + 1);
        let c = norm(c);
        let plain = |p: &[(P, bool)], c: &P| -> Option<bool> {
            self.dec1(p, c).or_else(|| self.dec_split(p, c))
        };
        if std::env::var_os("REL_SEARCH_LEANDEC").is_none() {
            return self.dec_smt(p, &c);
        }
        if std::env::var_os("REL_SEARCH_FULLDEC").is_none() {
            return self.dec1(p, &c);
        }
        // `decArithWith`: `decArithCore`, then on the condition with the path's equalities
        // substituted
        let core = |c: &P| -> Option<bool> {
            let has_ites = std::iter::once(c)
                .chain(p.iter().map(|q| &q.0))
                .any(|t| !ites_of(t).is_empty());
            if !has_ites {
                return plain(p, c);
            }
            // `iteLimit`: past it the Lean side skips the `ite` preparation
            let mut n_ites = 0;
            for t in std::iter::once(c).chain(p.iter().map(|q| &q.0)) {
                ite_occ(t, &mut n_ites);
            }
            if n_ites > ITE_LIMIT {
                return plain(p, c);
            }
            match self.ite_prep(p, c) {
                Some((p2, c2)) => plain(&p2, &c2),
                None => plain(p, c),
            }
        };
        core(&c).or_else(|| {
            let c2 = subst_eqs(p, &c);
            if c2 == c { None } else { core(&c2) }
        })
    }

    /// The default decision: the path's literal, else the whole path with the goal's negation
    /// (then the goal) handed to the SMT solvers, the goal last (the solver's slices start
    /// from it).
    fn dec_smt(&self, p: &[(P, bool)], c: &P) -> Option<bool> {
        if let Some(b) = lookup(p, c) {
            return Some(b);
        }
        let (a, pol) = lit_of(c);
        let mut q: Vec<(P, bool)> = p.to_vec();
        q.push((a.clone(), !pol));
        if self.refutes(&q) {
            return Some(true);
        }
        q.pop();
        q.push((a, pol));
        if self.refutes(&q) {
            return Some(false);
        }
        None
    }

    /// `decSplit` (with `decArith1`).
    fn dec_split(&self, p: &[(P, bool)], c: &P) -> Option<bool> {
        let mut vs = Vec::new();
        amt_vars(c, &mut vs);
        let mut seen = Vec::new();
        for v in vs {
            if seen.contains(&v) {
                continue;
            }
            seen.push(v);
            if let Some(b) = self.split_on(p, c, v) {
                return Some(b);
            }
        }
        None
    }

    fn split_on(&self, p: &[(P, bool)], c: &P, v: u64) -> Option<bool> {
        let cands = bnd_cands(p);
        let mut desc = cands.clone();
        desc.sort_by(|a, b| b.cmp(a));
        let mut asc = cands;
        asc.sort();
        let lo = desc.iter().copied().find(|&k| {
            small_int(k) && self.dec1(p, &br(BrOp::Blt, &var(v), &lit(k as u64))) == Some(false)
        })?;
        let hi = asc.iter().copied().find(|&k| {
            small_int(k) && self.dec1(p, &br(BrOp::Blt, &lit(k as u64), &var(v))) == Some(false)
        })?;
        if hi < lo || 64 < hi - lo {
            return None;
        }
        let mut r: Option<bool> = None;
        for k in lo..=hi {
            let w = k as u64;
            let p2: Vec<(P, bool)> = p
                .iter()
                .map(|q| (norm(&subst_var(v, w, &q.0)), q.1))
                .collect();
            if p2.iter().any(|q| matches!(&*q.0, Tm::Blit(x) if *x != q.1)) {
                continue;
            }
            let b = self.dec1(&p2, &norm(&subst_var(v, w, c)))?;
            match r {
                None => r = Some(b),
                Some(b0) if b0 != b => return None,
                _ => {}
            }
        }
        r
    }

    /// `itePrep` (with `decArith1`).
    fn ite_prep(&self, p: &[(P, bool)], c: &P) -> Option<(Path, P)> {
        match self.ite_simp(p, c) {
            Some((p1, c1)) => Some(self.ite_coll(&p1, &c1).unwrap_or((p1, c1))),
            None => self.ite_coll(p, c),
        }
    }

    fn ite_simp(&self, p: &[(P, bool)], c: &P) -> Option<(Path, P)> {
        let mut ds = Vec::new();
        for t in std::iter::once(c).chain(p.iter().map(|q| &q.0)) {
            ds.extend(ites_of(t));
        }
        let ds = dedup_terms(ds);
        let fx: Vec<(P, bool)> = ds
            .into_iter()
            .filter_map(|d| self.dec1(p, &d).map(|b| (d, b)))
            .collect();
        if fx.is_empty() {
            return None;
        }
        let f = |t: &P| norm(&fx.iter().fold(t.clone(), |t, (d, v)| ite_fix(d, *v, &t)));
        Some((p.iter().map(|q| (f(&q.0), q.1)).collect(), f(c)))
    }

    fn ite_coll(&self, p: &[(P, bool)], c: &P) -> Option<(Path, P)> {
        let mut ts = Vec::new();
        for t in std::iter::once(c).chain(p.iter().map(|q| &q.0)) {
            ites_t(t, &mut ts);
        }
        let ts = dedup_terms(ts);
        let rs: Vec<(P, P)> = ts
            .into_iter()
            .filter_map(|t| {
                let Tm::Ite(d, a, b) = &*t else { return None };
                if !(a.is_w() && b.is_w()) {
                    return None;
                }
                let eq = br(BrOp::Beq, a, b);
                let with = |v: bool| {
                    let mut q = p.to_vec();
                    q.push((d.clone(), v));
                    q
                };
                if self.dec1(&with(false), &eq) == Some(true) {
                    Some((t.clone(), a.clone()))
                } else if self.dec1(&with(true), &eq) == Some(true) {
                    Some((t.clone(), b.clone()))
                } else {
                    None
                }
            })
            .collect();
        if rs.is_empty() {
            return None;
        }
        let f = |t: &P| norm(&rs.iter().fold(t.clone(), |t, (t0, r)| ite_to(t0, r, &t)));
        Some((p.iter().map(|q| (f(&q.0), q.1)).collect(), f(c)))
    }
}

fn small_int(k: i64) -> bool {
    (-66..=66).contains(&k)
}

fn lit_ints(t: &P, out: &mut Vec<i64>) {
    out.extend(nodes(t).iter().filter_map(|u| u.as_lit().map(|k| k as i64)));
}

/// `bndCands`.
fn bnd_cands(p: &[(P, bool)]) -> Vec<i64> {
    let mut ks = Vec::new();
    for q in p {
        lit_ints(&q.0, &mut ks);
    }
    let mut out: Vec<i64> = Vec::new();
    for k in ks.into_iter().filter(|k| (-64..=64).contains(k)) {
        out.extend([k - 1, k, k + 1]);
    }
    out.extend([0, 31, -31, 32, -32, 63, -63, 64, -64]);
    let mut seen = Vec::new();
    out.retain(|k| {
        if seen.contains(k) {
            false
        } else {
            seen.push(*k);
            true
        }
    });
    out
}

fn tm_vars(t: &P, out: &mut Vec<u64>) {
    out.extend(nodes(t).iter().filter_map(|u| match &**u {
        Tm::Var(i) => Some(*i),
        _ => None,
    }));
}

/// `amtVars` (first occurrences; the user deduplicates).
fn amt_vars(t: &P, out: &mut Vec<u64>) {
    for u in nodes(t) {
        match &*u {
            Tm::Rop(ROp::Sll | ROp::Srl | ROp::Sra, _, b)
            | Tm::Rwop(RWOp::Sllw | RWOp::Srlw | RWOp::Sraw, _, b)
                if b.as_lit().is_none() =>
            {
                tm_vars(b, out)
            }
            _ => {}
        }
    }
}

/// Each node of a term DAG once, pre-order (Lean's order of first occurrences).
fn nodes(t: &P) -> Vec<P> {
    let mut seen = std::collections::HashSet::new();
    let mut out = Vec::new();
    fn go(t: &P, seen: &mut std::collections::HashSet<*const Tm>, out: &mut Vec<P>) {
        if !seen.insert(Rc::as_ptr(t)) {
            return;
        }
        out.push(t.clone());
        each_child(t, &mut |u| go(u, seen, out));
    }
    go(t, &mut seen, &mut out);
    out
}

/// The children of a term (in Lean's order).
fn each_child(t: &P, f: &mut dyn FnMut(&P)) {
    match &**t {
        Tm::Rop(_, a, b) | Tm::Rwop(_, a, b) | Tm::Br(_, a, b) | Tm::Ld(_, a, b) => {
            f(a);
            f(b)
        }
        Tm::Uop(_, a) | Tm::Sh(_, a, _) | Tm::Shw(_, a, _) | Tm::B2w(a) | Tm::Bnot(a) => f(a),
        Tm::St(_, m, a, x) | Tm::Ite(m, a, x) | Tm::Uf(_, m, a, x) => {
            f(m);
            f(a);
            f(x)
        }
        _ => {}
    }
}

/// A term with each child mapped (same constructor).
fn map_children(t: &P, f: &mut dyn FnMut(&P) -> P) -> P {
    mk(match &**t {
        Tm::Rop(o, a, b) => Tm::Rop(*o, f(a), f(b)),
        Tm::Rwop(o, a, b) => Tm::Rwop(*o, f(a), f(b)),
        Tm::Br(o, a, b) => Tm::Br(*o, f(a), f(b)),
        Tm::Ld(o, a, b) => Tm::Ld(*o, f(a), f(b)),
        Tm::Uop(o, a) => Tm::Uop(*o, f(a)),
        Tm::Sh(o, a, n) => Tm::Sh(*o, f(a), *n),
        Tm::Shw(o, a, n) => Tm::Shw(*o, f(a), *n),
        Tm::B2w(a) => Tm::B2w(f(a)),
        Tm::Bnot(a) => Tm::Bnot(f(a)),
        Tm::St(w, m, a, x) => Tm::St(*w, f(m), f(a), f(x)),
        Tm::Ite(m, a, x) => Tm::Ite(f(m), f(a), f(x)),
        Tm::Uf(k, m, a, x) => Tm::Uf(*k, f(m), f(a), f(x)),
        _ => return t.clone(),
    })
}

/// A bottom-up rewrite of a term DAG: `f` first (`Some`: the replacement), else the node with
/// its children rewritten; each shared node once.
fn rewrite(t: &P, f: &dyn Fn(&P) -> Option<P>) -> P {
    fn go(t: &P, f: &dyn Fn(&P) -> Option<P>, memo: &mut HashMap<*const Tm, P>) -> P {
        if let Some(r) = memo.get(&Rc::as_ptr(t)) {
            return r.clone();
        }
        let r = match f(t) {
            Some(r) => r,
            None => map_children(t, &mut |u| go(u, f, memo)),
        };
        memo.insert(Rc::as_ptr(t), r.clone());
        r
    }
    go(t, f, &mut HashMap::new())
}

/// `substVar`.
fn subst_var(v: u64, k: u64, t: &P) -> P {
    rewrite(t, &|u| {
        matches!(&**u, Tm::Var(i) if *i == v).then(|| lit(k))
    })
}

/// `itesOf` (first occurrences; its users deduplicate).
/// Lean `(itesOf t).length` added to `n` (occurrences in the tree, as Lean counts them; stops
/// past `ITE_LIMIT`).
fn ite_occ(t: &P, n: &mut usize) {
    if *n > ITE_LIMIT {
        return;
    }
    if matches!(&**t, Tm::Ite(..) | Tm::B2w(_)) {
        *n += 1;
    }
    each_child(t, &mut |u| ite_occ(u, n));
}

fn ites_of(t: &P) -> Vec<P> {
    nodes(t)
        .into_iter()
        .filter_map(|u| match &*u {
            Tm::Ite(d, ..) | Tm::B2w(d) => Some(d.clone()),
            _ => None,
        })
        .collect()
}

/// `itesT`.
fn ites_t(t: &P, out: &mut Vec<P>) {
    out.extend(nodes(t).into_iter().filter(|u| matches!(&**u, Tm::Ite(..))));
}

/// `iteFix`.
fn ite_fix(c: &P, v: bool, t: &P) -> P {
    fn go(c: &P, v: bool, t: &P, memo: &mut HashMap<*const Tm, P>) -> P {
        if let Some(r) = memo.get(&Rc::as_ptr(t)) {
            return r.clone();
        }
        let r = match &**t {
            Tm::Ite(d, a, b) if Rc::ptr_eq(d, c) => go(c, v, if v { a } else { b }, memo),
            Tm::B2w(d) if Rc::ptr_eq(d, c) => lit(u64::from(v)),
            _ => map_children(t, &mut |u| go(c, v, u, memo)),
        };
        memo.insert(Rc::as_ptr(t), r.clone());
        r
    }
    go(c, v, t, &mut HashMap::new())
}

/// `iteTo`.
fn ite_to(t0: &P, r: &P, t: &P) -> P {
    rewrite(t, &|u| Rc::ptr_eq(u, t0).then(|| r.clone()))
}

/// `eqOf`: a path literal that equates a word term with a constant (`a == k`, or `u + c == 0`).
fn eq_of(q: &(P, bool)) -> Option<(P, u64)> {
    if !q.1 {
        return None;
    }
    let Tm::Br(BrOp::Beq, a, k) = &*q.0 else {
        return None;
    };
    let k = k.as_lit()?;
    match &**a {
        Tm::Lit(_) => None,
        Tm::Rop(ROp::Add, u, c) if c.as_lit().is_some() && k == 0 && u.is_w() => {
            Some((u.clone(), 0u64.wrapping_sub(c.as_lit().unwrap_or(0))))
        }
        _ => a.is_w().then(|| (a.clone(), k)),
    }
}

/// `substEqs`: the condition with every term the path equates with a constant replaced by it.
fn subst_eqs(p: &[(P, bool)], c: &P) -> P {
    let t = p.iter().filter_map(eq_of).fold(c.clone(), |t, (u, k)| {
        crate::search::jump::replace_tm(&u, &lit(k), &t)
    });
    norm(&t)
}
