//! The Lean certificate proposer's search, in Rust (docs/implementation/relational-checker.md
//! §5): cut points at loop heads and latches for a list of visit ratios, filtered by how the
//! segments end (`endsAlign`); symbolic samples at the cuts; invariants affine modulo 2^64 in the
//! left variables; candidate facts pruned by Houdini until inductive; the first certificate this
//! module's own check accepts. Lean's `NoCompiler.Rel.Certificate.InferBase` and the per-ISA
//! `Infer.lean`, with the generic checker's exploration (`Rel/Checker/Gen/Check.lean`) ported so
//! that every decision is Rust's (the SMT solvers), and Lean only checks the one certificate.
//!
//! Untrusted, like Lean's: a wrong proposal is rejected by the Lean checker.
//! The instruction set enters through [`Isa`]: its symbolic step, its branch targets, and the
//! registers an invariant ranges over.

pub(crate) mod bytes;
pub(crate) mod check;
pub(crate) mod dec;
pub(crate) mod infer;
pub(crate) mod ir;
pub(crate) mod jump;
pub(crate) mod reorder;

use crate::equivalence::Side as Func;
use crate::symbolic::arithmetic::norm::{LinW, lin, lit_of, norm};
use crate::symbolic::term::*;
use serde_json::{Map, Value, json};
use std::cell::{Cell, RefCell};
use std::collections::HashMap;
use std::rc::Rc;

/// Known conditions: an atom and its value (Lean `Path`).
pub(crate) type Path = Vec<(P, bool)>;

/// Where a flag value came from (an ISA's own provenance, kept across instructions so that a
/// conditional branch reads one comparison, as Lean's derived flag slots do).
#[derive(Clone, Debug)]
pub(crate) struct Tag {
    pub kind: u8,
    pub a: P,
    pub b: P,
    pub size: u8,
}

/// One side's symbolic state (Lean `Side`; `regs` holds every slot the ISA uses).
#[derive(Clone)]
pub(crate) struct Side {
    pub pc: Option<u64>,
    pub regs: Vec<P>,
    pub tags: Vec<Option<Tag>>,
    pub mem: P,
}

impl Side {
    pub fn get(&self, r: usize) -> P {
        self.regs.get(r).cloned().unwrap_or_else(|| var(r as u64))
    }
    pub fn set(&mut self, r: usize, t: P) {
        if r < self.regs.len() {
            self.regs[r] = t;
            self.tags[r] = None;
        }
    }
}

/// The outcome of one symbolic step (Lean `Res`).
pub(crate) enum Res {
    Next(Side),
    Fork(P, Side, Side),
    Dead,
    Stuck,
    /// An indirect jump split by value (Lean `Res.cases`): the side of a condition that holds.
    Cases(Vec<(P, Side)>),
}

/// An instruction set as the search uses it (Lean `Gen.Isa` and the per-ISA inference data).
pub(crate) trait Isa {
    /// Register slots of a side (certificate registers first).
    fn nslots(&self) -> usize;
    fn sp(&self) -> usize;
    /// The return-link register (Lean `Isa.ra`).
    fn ra(&self) -> usize {
        1
    }
    fn in_dom(&self, pc: u64) -> bool;
    /// One instruction; `ld` resolves a load under the current path. `exit`: the certificate's exit
    /// addresses (outside the domain), which a direct branch may also reach.
    fn sym(
        &self,
        pc: u64,
        s: &Side,
        ld: &dyn Fn(LdOp, &P, &P) -> P,
        exit: &dyn Fn(u64) -> bool,
    ) -> Res;
    /// The instruction addresses of the domain, ascending.
    fn pcs(&self) -> Vec<u64>;
    /// The address after the instruction at `pc`.
    fn next_pc(&self, pc: u64) -> u64;
    /// A direct branch's target.
    fn target(&self, pc: u64) -> Option<u64>;
    /// The instruction can continue at the next one (for loop detection).
    fn falls(&self, pc: u64) -> bool;
    /// The cut point standing for a back edge from `pc` to `h` (a flag branch: the comparison).
    fn latch(&self, _h: u64, pc: u64) -> u64 {
        pc
    }
    /// The registers an invariant ranges over.
    fn inv_regs(&self) -> Vec<usize>;
    /// The argument registers a degree-2 relation may use.
    fn arg_regs(&self) -> Vec<usize>;
    /// `var i` is an entry argument (`entryVars`).
    fn entry_var(&self, i: u64) -> bool;
    /// Candidate facts include signed comparisons.
    fn signed_facts(&self) -> bool;
    /// A constant invariant value must be a word.
    fn const_needs_w(&self) -> bool;
    /// Registers compared at a return besides the results (callee-saved).
    fn keep(&self) -> Vec<usize>;
    /// 32-bit registers (Thumb-2): invariants over low words (`strip32`, `lowMask`), stack slots
    /// at masked addresses, counters among the entry registers r0–r14, no scaled or product facts.
    fn low32(&self) -> bool {
        false
    }
    /// The visit ratios tried for each choice of cuts.
    fn ratios(&self) -> &'static [(usize, usize)] {
        &infer::LOOP_RATIOS
    }
}

pub(crate) fn var(i: u64) -> P {
    mk(Tm::Var(i))
}
pub(crate) fn hv(s: bool, r: u64) -> P {
    mk(Tm::Hv(s, r))
}
pub(crate) fn mvar(j: u64) -> P {
    mk(Tm::Mvar(j))
}
pub(crate) fn ld(op: LdOp, m: &P, a: &P) -> P {
    mk(Tm::Ld(op, m.clone(), a.clone()))
}
pub(crate) fn st(w: u64, m: &P, a: &P, v: &P) -> P {
    mk(Tm::St(w, m.clone(), a.clone(), v.clone()))
}
pub(crate) fn ite(c: &P, a: &P, b: &P) -> P {
    mk(Tm::Ite(c.clone(), a.clone(), b.clone()))
}

/// `ldOfWidth`.
pub(crate) fn ld_of_width(w: u64) -> LdOp {
    match w {
        1 => LdOp::Lbu,
        2 => LdOp::Lhu,
        4 => LdOp::Lwu,
        _ => LdOp::Ld,
    }
}

/// `entrySide e`.
pub(crate) fn entry_side(n: usize, e: u64) -> Side {
    Side {
        pc: Some(e),
        regs: (0..n as u64).map(var).collect(),
        tags: vec![None; n],
        mem: mvar(0),
    }
}

/// `stores`: address and width of each store of a memory term.
pub(crate) fn stores(m: &P) -> Vec<(P, u64)> {
    let mut out = Vec::new();
    let mut m = m.clone();
    while let Tm::St(w, m2, a, _) = &*m.clone() {
        out.push((a.clone(), *w));
        m = m2.clone();
    }
    out
}

/// `base`: the memory below the stores.
pub(crate) fn mem_base(m: &P) -> P {
    let mut m = m.clone();
    while let Tm::St(_, m2, _, _) = &*m.clone() {
        m = m2.clone();
    }
    m
}

/// `noHv`.
pub(crate) fn no_hv(t: &P) -> bool {
    match &**t {
        Tm::Hv(..) => false,
        Tm::Rop(_, a, b) | Tm::Rwop(_, a, b) | Tm::Br(_, a, b) | Tm::Ld(_, a, b) => {
            no_hv(a) && no_hv(b)
        }
        Tm::Uop(_, a) | Tm::Sh(_, a, _) | Tm::Shw(_, a, _) | Tm::B2w(a) | Tm::Bnot(a) => no_hv(a),
        Tm::St(_, m, a, v) | Tm::Ite(m, a, v) | Tm::Uf(_, m, a, v) => {
            no_hv(m) && no_hv(a) && no_hv(v)
        }
        _ => true,
    }
}

/// `List.eraseDups` on shared terms.
pub(crate) fn dedup_terms(xs: Vec<P>) -> Vec<P> {
    let mut out: Vec<P> = Vec::new();
    for x in xs {
        if !out.iter().any(|y| Rc::ptr_eq(y, &x)) {
            out.push(x);
        }
    }
    out
}

/// `List.eraseDups`.
pub(crate) fn dedup<T: PartialEq>(xs: Vec<T>) -> Vec<T> {
    let mut out: Vec<T> = Vec::new();
    for x in xs {
        if !out.contains(&x) {
            out.push(x);
        }
    }
    out
}

/// Lean's `Array.qsort` (median of three, Lomuto partition): the same order of ties.
pub(crate) fn qsort<T: Clone>(xs: Vec<T>, lt: &dyn Fn(&T, &T) -> bool) -> Vec<T> {
    let mut a = xs;
    if a.is_empty() {
        return a;
    }
    fn sort<T: Clone>(a: &mut Vec<T>, lo: usize, hi: usize, lt: &dyn Fn(&T, &T) -> bool) {
        if lo < hi {
            let mid = (lo + hi) / 2;
            if lt(&a[mid], &a[lo]) {
                a.swap(lo, mid);
            }
            if lt(&a[hi], &a[lo]) {
                a.swap(lo, hi);
            }
            if lt(&a[mid], &a[hi]) {
                a.swap(mid, hi);
            }
            let pivot = a[hi].clone();
            let mut i = lo;
            for k in lo..hi {
                if lt(&a[k], &pivot) {
                    a.swap(i, k);
                    i += 1;
                }
            }
            a.swap(i, hi);
            let m = i;
            if m >= hi {
                return;
            }
            sort(a, lo, m, lt);
            sort(a, m + 1, hi, lt);
        }
    }
    let hi = a.len() - 1;
    sort(&mut a, 0, hi, lt);
    a
}

fn val2(x: u64) -> u32 {
    if x == 0 { 64 } else { x.trailing_zeros() }
}

fn inv_odd(u: u64) -> u64 {
    let mut x = u;
    for _ in 0..7 {
        x = x.wrapping_mul(2u64.wrapping_sub(u.wrapping_mul(x)));
    }
    x
}

/// Lean's `solveMod`: some solution of `A x = b` over ℤ/2^64 (rows `coeffs ++ [rhs]`).
pub(crate) fn solve_mod(n: usize, rows: Vec<Vec<u64>>) -> Option<Vec<u64>> {
    let mut rs = rows;
    let g = |row: &Vec<u64>, c: usize| row.get(c).copied().unwrap_or(0);
    let mut piv: Vec<(usize, usize)> = Vec::new();
    let mut r = 0;
    for c in 0..n {
        let mut best: Option<usize> = None;
        for i in r..rs.len() {
            let v = val2(g(&rs[i], c));
            if v < 64 {
                match best {
                    None => best = Some(i),
                    Some(j) => {
                        if v < val2(g(&rs[j], c)) {
                            best = Some(i)
                        }
                    }
                }
            }
        }
        if let Some(i) = best {
            rs.swap(i, r);
            let p = g(&rs[r], c);
            let v = val2(p);
            let u = inv_odd(p >> v);
            for j in 0..rs.len() {
                if j != r {
                    let e = g(&rs[j], c);
                    if e != 0 {
                        let f = (e >> v).wrapping_mul(u);
                        let rr = rs[r].clone();
                        rs[j] = rs[j]
                            .iter()
                            .zip(rr.iter())
                            .map(|(a, b)| a.wrapping_sub(f.wrapping_mul(*b)))
                            .collect();
                    }
                }
            }
            piv.push((r, c));
            r += 1;
        }
    }
    for row in rs.iter().skip(r) {
        if g(row, n) != 0 {
            return None;
        }
    }
    let mut x = vec![0u64; n];
    for &(i, c) in piv.iter().rev() {
        let row = &rs[i];
        let mut rhs = g(row, n);
        for (c2, xc) in x.iter().enumerate().take(n).skip(c + 1) {
            rhs = rhs.wrapping_sub(g(row, c2).wrapping_mul(*xc));
        }
        let p = g(row, c);
        let v = val2(p);
        if v > 0 && v < 64 && rhs % (1u64 << v) != 0 {
            return None;
        }
        if v >= 64 {
            // a zero pivot is never chosen
            return None;
        }
        x[c] = (rhs >> v).wrapping_mul(inv_odd(p >> v));
    }
    Some(x)
}

/// `coeffOf`.
pub(crate) fn coeff_of(l: &LinW, a: Option<&P>) -> u64 {
    match a {
        None => l.c,
        Some(t) => {
            l.ts.iter()
                .find(|(_, u)| Rc::ptr_eq(u, t))
                .map(|x| x.0)
                .unwrap_or(0)
        }
    }
}

/// `Path.lookup`: what the path says about a normalised condition, syntactically.
fn lookup(p: &[(P, bool)], c: &P) -> Option<bool> {
    if let Tm::Blit(b) = &**c {
        return Some(*b);
    }
    let (a, pol) = lit_of(c);
    p.iter().find(|q| Rc::ptr_eq(&q.0, &a)).map(|q| q.1 == pol)
}

/// The decisions of the search: the path's literals, then the SMT solvers (memoised). Lean's
/// A decision's key: the path (by term) and the goal.
pub(crate) type DecKey = (Vec<(usize, bool)>, usize);

/// A refutation query's microseconds, result and literals.
pub(crate) type SlowQuery = (u128, bool, Vec<(P, bool)>);

/// `decInfer` with `REL_SMT`.
#[derive(Default)]
pub(crate) struct Dec {
    memo: RefCell<HashMap<Vec<(usize, bool)>, bool>>,
    pub queries: Cell<usize>,
    pub hits: Cell<usize>,
    pub ref_us: Cell<u128>,
    pub decs: Cell<usize>,
    pub pres_us: Cell<u128>,
    pub pres_hits: Cell<usize>,
    /// `decArith1` answers by path and goal.
    pub(crate) memo1: RefCell<HashMap<DecKey, Option<bool>>>,
    /// Lean `decBytes` on top (the checker with reorder blocks).
    pub(crate) bytes: Cell<bool>,
    /// the slowest refutation queries: microseconds, result, literals (`REL_SEARCH_SLOW` folded in)
    pub(crate) slow: RefCell<Vec<SlowQuery>>,
}

impl Dec {
    /// The literals are contradictory (memoised).
    pub fn refutes(&self, lits: &[(P, bool)]) -> bool {
        let key: Vec<(usize, bool)> = lits
            .iter()
            .map(|(t, b)| (Rc::as_ptr(t) as usize, *b))
            .collect();
        if let Some(b) = self.memo.borrow().get(&key) {
            self.hits.set(self.hits.get() + 1);
            return *b;
        }
        self.queries.set(self.queries.get() + 1);
        let t0 = std::time::Instant::now();
        // `REL_SEARCH_LEANDEC=1`: the port of Lean's decision only; `=both`: it first, then SMT
        let b = match std::env::var("REL_SEARCH_LEANDEC").ok().as_deref() {
            Some("both") => {
                crate::symbolic::arithmetic::decide::refutes(lits)
                    || crate::smt::tm::refutes_full(lits)
            }
            Some(_) => crate::symbolic::arithmetic::decide::refutes(lits),
            // a quick SMT attempt, then Lean's Presburger refutation (interval facts with case
            // splits, which the bit-vector solvers can find hard), then the SMT solvers in full
            None => {
                crate::smt::tm::refutes_quick(lits) || {
                    let t1 = std::time::Instant::now();
                    // (on the goal and the literals Lean deems relevant to it, as `decArith1`:
                    // a contradictory subset refutes the path)
                    let pres = std::env::var_os("REL_SEARCH_NOPRES").is_none()
                        && lits.split_last().is_some_and(|(g, p)| {
                            let mut q = vec![g.clone()];
                            q.extend(crate::symbolic::arithmetic::decide::relevant(p, g));
                            crate::symbolic::arithmetic::decide::refutes(&q)
                        });
                    self.pres_us
                        .set(self.pres_us.get() + t1.elapsed().as_micros());
                    if pres {
                        self.pres_hits.set(self.pres_hits.get() + 1);
                    }
                    pres || crate::smt::tm::refutes_full(lits)
                }
            }
        };
        self.ref_us
            .set(self.ref_us.get() + t0.elapsed().as_micros());
        if self.queries.get() % 20 == 0 && std::env::var_os("REL_SEARCH_DEBUG").is_some() {
            thread_local!(static T0: std::time::Instant = std::time::Instant::now());
            eprintln!(
                "dec: {} s, {} decisions, {} refutations ({} ms; Presburger {} ms, {} refuted), {} hits",
                T0.with(|t| t.elapsed().as_secs()),
                self.decs.get(),
                self.queries.get(),
                self.ref_us.get() / 1000,
                self.pres_us.get() / 1000,
                self.pres_hits.get(),
                self.hits.get()
            );
        }
        {
            let us = t0.elapsed().as_micros();
            let mut sl = self.slow.borrow_mut();
            if sl.len() < 10 || sl.last().is_some_and(|e| e.0 < us) {
                sl.push((us, b, lits.to_vec()));
                sl.sort_by_key(|e| std::cmp::Reverse(e.0));
                sl.truncate(10);
            }
        }
        if let Some(d) = std::env::var_os("REL_SEARCH_SLOW") {
            let ms = t0.elapsed().as_millis();
            if ms >= 50 {
                use std::io::Write;
                if let Ok(mut f) = std::fs::OpenOptions::new()
                    .create(true)
                    .append(true)
                    .open(d)
                {
                    let ls: Vec<String> = lits
                        .iter()
                        .map(|(t, b)| format!("{b} {}", tm_lean(t)))
                        .collect();
                    let _ = writeln!(f, ";; {ms} ms {b} {}\n{}", lits.len(), ls.join("\n"));
                }
            }
        }
        self.memo.borrow_mut().insert(key, b);
        b
    }
}

/// `factsPath`.
pub(crate) fn facts_path(fs: &[P]) -> Path {
    fs.iter().map(|f| lit_of(&norm(f))).collect()
}

/// `inZone` (Gen's: below the entry sp register `sp`).
pub(crate) fn in_zone(sp: usize, z: u64, a: &P, w: u64) -> bool {
    match lin(a).sub(&lin(&var(sp as u64))).constant() {
        Some(k) => {
            let nk = k.wrapping_neg();
            w <= nk && nk <= z
        }
        None => false,
    }
}

// ------------------------------------------------------------------------------------------
// Lean text of terms and certificates (`tmLean`, `Cert.toLean`)

fn hex_w(w: u64) -> String {
    format!("0x{w:x}#64")
}

fn op_name<T: std::fmt::Debug>(o: T) -> String {
    let s = format!("{o:?}");
    let mut c = s.chars();
    match c.next() {
        Some(f) => format!(".{}{}", f.to_lowercase(), c.as_str()),
        None => s,
    }
}

/// `tmLean`.
pub(crate) fn tm_lean(t: &P) -> String {
    match &**t {
        Tm::Var(i) => format!("(.var {i})"),
        Tm::Hv(s, r) => format!("(.hv {s} {r})"),
        Tm::Lit(w) => format!("(.lit {})", hex_w(*w)),
        Tm::Rop(o, a, b) => format!("(.rop {} {} {})", op_name(o), tm_lean(a), tm_lean(b)),
        Tm::Rwop(o, a, b) => format!("(.rwop {} {} {})", op_name(o), tm_lean(a), tm_lean(b)),
        Tm::Uop(o, a) => format!("(.uop {} {})", op_name(o), tm_lean(a)),
        Tm::Sh(o, a, n) => format!("(.sh {} {} {n})", op_name(o), tm_lean(a)),
        Tm::Shw(o, a, n) => format!("(.shw {} {} {n})", op_name(o), tm_lean(a)),
        Tm::Ld(o, m, a) => format!("(.ld {} {} {})", op_name(o), tm_lean(m), tm_lean(a)),
        Tm::B2w(c) => format!("(.b2w {})", tm_lean(c)),
        Tm::Blit(b) => format!("(.blit {b})"),
        Tm::Br(o, a, b) => format!("(.br {} {} {})", op_name(o), tm_lean(a), tm_lean(b)),
        Tm::Bnot(c) => format!("(.bnot {})", tm_lean(c)),
        Tm::Ite(c, a, b) => format!("(.ite {} {} {})", tm_lean(c), tm_lean(a), tm_lean(b)),
        Tm::Mvar(j) => format!("(.mvar {j})"),
        Tm::St(w, m, a, v) => format!("(.st {w} {} {} {})", tm_lean(m), tm_lean(a), tm_lean(v)),
        Tm::Uf(k, a, b, c) => format!("(.uf {k} {} {} {})", tm_lean(a), tm_lean(b), tm_lean(c)),
    }
}

pub(crate) fn list_lean<T>(xs: &[T], f: impl Fn(&T) -> String) -> String {
    format!("[{}]", xs.iter().map(f).collect::<Vec<_>>().join(", "))
}

/// A parsed certificate term (`certificate::T`) as a search term.
pub(crate) fn of_t(t: &crate::certificate::T) -> Option<P> {
    use crate::certificate::T;
    Some(match t {
        T::Var(i) => var(*i),
        T::Hv(s, r) => hv(*s, *r),
        T::Lit(w) => lit(*w),
        T::Blit(b) => blit(*b),
        T::Mvar(j) => mvar(*j),
        T::Rop(o, a, b) => rop(ROp::parse(o)?, &of_t(a)?, &of_t(b)?),
        T::Rwop(o, a, b) => rwop(RWOp::parse(o)?, &of_t(a)?, &of_t(b)?),
        T::Br(o, a, b) => br(BrOp::parse(o)?, &of_t(a)?, &of_t(b)?),
        T::Uop(o, a) => mk(Tm::Uop(UOp::parse(o)?, of_t(a)?)),
        T::Sh(o, a, n) => sh(ShOp::parse(o)?, &of_t(a)?, *n),
        T::Shw(o, a, n) => mk(Tm::Shw(ShWOp::parse(o)?, of_t(a)?, *n)),
        T::Ld(o, m, a) => ld(LdOp::parse(o)?, &of_t(m)?, &of_t(a)?),
        T::B2w(c) => b2w(&of_t(c)?),
        T::Bnot(c) => bnot(&of_t(c)?),
        T::Ite(c, a, b) => ite(&of_t(c)?, &of_t(a)?, &of_t(b)?),
        T::St(w, m, a, v) => st(*w, &of_t(m)?, &of_t(a)?, &of_t(v)?),
        T::Uf(k, a, b, c) => mk(Tm::Uf(*k, of_t(a)?, of_t(b)?, of_t(c)?)),
    })
}

/// A run of the search on one pair: the certificate (as Lean) when the search's check accepts
/// one, and what it did.
pub(crate) struct Outcome {
    pub cert: Option<String>,
    pub stats: infer::Stats,
    pub queries: usize,
    pub why: Option<String>,
}

/// Search a certificate for two sides; `pre` the entry facts (each cut gets them too, as the
/// drivers add them to the Lean proposer's cuts).
#[allow(clippy::too_many_arguments)]
pub(crate) fn run(
    l: &dyn Isa,
    el: u64,
    r: &dyn Isa,
    er: u64,
    outs: Vec<usize>,
    zone: u64,
    pre: Vec<P>,
    min: bool,
) -> Outcome {
    let pair = check::Pair { l, r, el, er };
    let dec = Dec::default();
    let mut stats = infer::Stats::default();
    let (x, ok) = infer::infer(&pair, &dec, outs, zone, pre, min, &mut stats);
    // loop-free: Lean's `infer` has only the base certificate to try, so it is proposed even when
    // this check (opaque loads, undecoded instructions) does not confirm it; Lean's one check
    // decides
    let loop_free = stats.tries == 0 && stats.checks == 1;
    if loop_free && !ok && std::env::var_os("REL_SEARCH_DEBUG").is_some() {
        eprintln!("loop-free why: {:?}", pair.explain(&dec, &x));
    }
    if loop_free && !ok {
        return Outcome {
            cert: Some(x.to_lean()),
            stats,
            queries: dec.queries.get(),
            why: Some("loop-free: the base certificate, not confirmed here (Lean decides)".into()),
        };
    }
    let why = if ok {
        None
    } else if stats.tries == 0 && stats.checks == 0 {
        // one side has loops, the other none: nothing to pair (as Lean's `infer`)
        Some("no pairing of the loops (one side has none)".into())
    } else if stats.tries > 0 && stats.solved == 0 {
        // (exploring the loops without cuts would only run out of fuel)
        Some(format!(
            "no choice of cuts aligns the segment ends ({} tries)",
            stats.tries
        ))
    } else {
        pair.explain(&dec, &x)
    };
    Outcome {
        cert: ok.then(|| x.to_lean()),
        stats,
        queries: dec.queries.get(),
        why,
    }
}

/// The ported search on an untyped pair: the certificate (Lean source) when its own check
/// accepts one, its statistics in the report's `search` field
/// (`REL_SEARCH_DEBUG`: printed; `REL_SEARCH_ONLY`: exit after the search).
#[allow(clippy::too_many_arguments)]
pub(crate) fn ported_search<I: Isa>(
    new: fn(&Func) -> Result<I, String>,
    kernel: bool,
    l: &Func,
    r: &Func,
    outs: &[u8],
    zone: u64,
    pre: &Option<Vec<crate::symbolic::term::P>>,
    res: &mut Map<String, Value>,
) -> Option<String> {
    let Some(pre) = pre.clone() else {
        crate::checker::general::search_only("skipped (a fact given as Lean)");
        return None;
    };
    let start = std::time::Instant::now();
    let (sl, sr) = match (new(l), new(r)) {
        (Ok(a), Ok(b)) => (a, b),
        (Err(e), _) | (_, Err(e)) => {
            res.insert("search".into(), json!({ "error": e }));
            return None;
        }
    };
    let out = crate::search::run(
        &sl,
        l.entry,
        &sr,
        r.entry,
        outs.iter().map(|&x| x as usize).collect(),
        zone,
        pre,
        kernel,
    );
    res.insert(
        "search".into(),
        json!({
            "found": out.cert.is_some(),
            "tries": out.stats.tries,
            "solved": out.stats.solved,
            "checks": out.stats.checks,
            "smt_queries": out.queries,
            "seconds": (start.elapsed().as_secs_f64() * 100.0).round() / 100.0,
            "why": out.why,
        }),
    );
    if std::env::var_os("REL_SEARCH_DEBUG").is_some() {
        eprintln!("search: {}", res["search"]);
        eprintln!("search cert: {:?}", out.cert);
        if std::env::var_os("REL_SEARCH_ONLY").is_some() {
            std::process::exit(0);
        }
    }
    out.cert
}

/// The cuts of a given certificate (its Lean text) whose address is not an instruction of its
/// side: such a cut is never reached, and the exploration runs to its fuel (a fast reason for
/// what is otherwise a long Stage 1). Empty when the text does not parse or a cut is `retL`.
/// A side's instructions, in words: `N instructions in [a, b]`.
fn extent(pcs: &[u64]) -> String {
    match (pcs.iter().min(), pcs.iter().max()) {
        (Some(a), Some(b)) => format!("{} instructions in [{a:#x}, {b:#x}]", pcs.len()),
        _ => "no instructions".into(),
    }
}

pub(crate) fn misplaced_cuts<I: Isa>(
    new: fn(&Func) -> Result<I, String>,
    l: &Func,
    r: &Func,
    text: &str,
) -> Vec<String> {
    if text.contains("retL := true") {
        return vec![];
    }
    let (Ok(sl), Ok(sr), Ok(x)) = (
        new(l),
        new(r),
        crate::certificate::search_cert_of_lean(text),
    ) else {
        return vec![];
    };
    let mut out = vec![];
    for c in &x.cuts {
        if !sl.in_dom(c.pc_l) {
            out.push(format!(
                "cut at {:#x}: not an instruction of the left side ({})",
                c.pc_l,
                extent(&sl.pcs())
            ));
        }
        if !sr.in_dom(c.pc_r) {
            out.push(format!(
                "cut at {:#x} (right {:#x}): not an instruction of the right side ({})",
                c.pc_l,
                c.pc_r,
                extent(&sr.pcs())
            ));
        }
    }
    out
}

/// `REL_CERT_EXPLAIN`: the port's own check of a given certificate (its Lean text) with Rust's
/// decisions, and the first failing pair of path ends (diagnosis only; Lean's check decides).
pub(crate) fn explain_given<I: Isa>(
    new: fn(&Func) -> Result<I, String>,
    l: &Func,
    r: &Func,
    text: &str,
    blocks: &[String],
    pre: &[P],
) -> Value {
    let (sl, sr) = match (new(l), new(r)) {
        (Ok(a), Ok(b)) => (a, b),
        (Err(e), _) | (_, Err(e)) => return json!({ "error": e }),
    };
    let mut x = match crate::certificate::search_cert_of_lean(text) {
        Ok(x) => x,
        Err(e) => return json!({ "error": e }),
    };
    x.pre.extend(pre.iter().cloned());
    let start = std::time::Instant::now();
    let pair = check::Pair {
        l: &sl,
        r: &sr,
        el: l.entry,
        er: r.entry,
    };
    let dec = Dec::default();
    // Lean `checkB`'s decision: `decBytes` on top
    dec.bytes.set(!blocks.is_empty());
    let (ok, why) = if blocks.is_empty() {
        if std::env::var_os("REL_EXPLAIN_ALL").is_some() {
            let all = pair.explain_all(&dec, &x);
            (all.is_empty(), (!all.is_empty()).then(|| all.join("\n")))
        } else {
            let ok = pair.check(&dec, &x);
            (ok, if ok { None } else { pair.explain(&dec, &x) })
        }
    } else {
        let bs = match blocks
            .iter()
            .map(|b| crate::certificate::search_block_of_lean(b))
            .collect::<Result<Vec<_>, _>>()
        {
            Ok(bs) => bs,
            Err(e) => return json!({ "error": e }),
        };
        let wf = x.cuts.iter().all(|c| {
            c.vars.iter().all(|&v| v >= 32)
                && c.regs_l.iter().chain(c.regs_r.iter()).all(|q| no_hv(&q.1))
        });
        let why = if wf {
            reorder::check_with_blocks(&pair, &dec, &x, &bs, sl.ra() as u64)
        } else {
            Some("a cut is not well formed".into())
        };
        (why.is_none(), why)
    };
    json!({
        "accepts": ok,
        "why": why,
        // the first failure's segment (`entry`, `cut 0x…`) and reason, as Lean's `first_failure`
        "first_failure": why.as_deref().map(|w| {
            let (seg, what) = w.split_once(": ").unwrap_or(("", w));
            json!({"seg": seg, "what": what})
        }),
        "smt_queries": dec.queries.get(),
        "seconds": (start.elapsed().as_secs_f64() * 100.0).round() / 100.0,
        "decider": dec.json(),
    })
}

impl Dec {
    /// The decider's numbers in the schema of Lean's `Obs.Stats` (`stage1_stats.decider`).
    pub(crate) fn json(&self) -> Value {
        let slow: Vec<Value> = self
            .slow
            .borrow()
            .iter()
            .map(|(us, b, lits)| {
                let path: Vec<Value> = lits
                    .iter()
                    .map(|(t, v)| json!({"c": tm_lean(t), "v": v}))
                    .collect();
                json!({"ns": us * 1000, "result": b, "path_len": lits.len(), "path": path})
            })
            .collect();
        json!({
            "decisions": self.decs.get(),
            "refute_calls": self.queries.get(),
            "refute_ns": self.ref_us.get() * 1000,
            "presburger_ns": self.pres_us.get() * 1000,
            "presburger_refuted": self.pres_hits.get(),
            "memo_hits": self.hits.get(),
            "slowest": slow,
        })
    }
}
