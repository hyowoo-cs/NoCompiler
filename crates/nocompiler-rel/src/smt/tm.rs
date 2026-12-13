//! Lean terms (`symbolic::term::Tm`) as QF_BV queries, and a persistent incremental solver for the
//! many small questions of certificate search (`search`): Lean's `Rel/Checker/Smt.lean`
//! (`smtW`, `smtB`, `smtScript`), with the 32-bit and one-operand operations translated too.
//! Loads (a narrow one at its width, extended), memories and the remaining operations are one
//! uninterpreted constant per distinct term,
//! which only weakens a query (an `unsat` stays an `unsat` of the real meaning). Untrusted: a
//! wrong answer only makes the search propose a certificate the Lean check rejects.

use crate::symbolic::term::*;
use std::collections::HashMap;
use std::io::{BufRead, BufReader, Write};
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};
use std::rc::Rc;

#[derive(Default)]
struct Enc {
    atoms: HashMap<*const Tm, String>,
    decls: Vec<String>,
}

fn bv(w: u64) -> String {
    format!("#x{w:016x}")
}

impl Enc {
    fn atom(&mut self, t: &P, sort: &str) -> String {
        if let Some(n) = self.atoms.get(&Rc::as_ptr(t)) {
            return n.clone();
        }
        let n = format!("a{}", self.atoms.len());
        self.decls.push(format!("(declare-fun {n} () {sort})"));
        self.atoms.insert(Rc::as_ptr(t), n.clone());
        n
    }
    fn lo(x: &str) -> String {
        format!("((_ extract 31 0) {x})")
    }
    fn sx(x: String) -> String {
        format!("((_ sign_extend 32) {x})")
    }
    fn zx(x: String) -> String {
        format!("((_ zero_extend 32) {x})")
    }
    fn w(&mut self, t: &P) -> String {
        match &**t {
            Tm::Lit(x) => bv(*x),
            Tm::Rop(op, a, b) => {
                let (x, y) = (self.w(a), self.w(b));
                let sh = format!("(bvand {y} #x000000000000003f)");
                let (one, zero) = (bv(1), bv(0));
                match op {
                    ROp::Add => format!("(bvadd {x} {y})"),
                    ROp::Sub => format!("(bvsub {x} {y})"),
                    ROp::Mul => format!("(bvmul {x} {y})"),
                    ROp::And => format!("(bvand {x} {y})"),
                    ROp::Or => format!("(bvor {x} {y})"),
                    ROp::Xor => format!("(bvxor {x} {y})"),
                    ROp::Sll => format!("(bvshl {x} {sh})"),
                    ROp::Srl => format!("(bvlshr {x} {sh})"),
                    ROp::Sra => format!("(bvashr {x} {sh})"),
                    ROp::Slt => format!("(ite (bvslt {x} {y}) {one} {zero})"),
                    ROp::Sltu => format!("(ite (bvult {x} {y}) {one} {zero})"),
                    ROp::Max => format!("(ite (bvslt {x} {y}) {y} {x})"),
                    ROp::Min => format!("(ite (bvslt {x} {y}) {x} {y})"),
                    ROp::Maxu => format!("(ite (bvult {x} {y}) {y} {x})"),
                    ROp::Minu => format!("(ite (bvult {x} {y}) {x} {y})"),
                    ROp::Andn => format!("(bvand {x} (bvnot {y}))"),
                    ROp::Orn => format!("(bvor {x} (bvnot {y}))"),
                    ROp::Xnor => format!("(bvnot (bvxor {x} {y}))"),
                    ROp::Sh1add => format!("(bvadd (bvshl {x} {one}) {y})"),
                    ROp::Sh2add => format!("(bvadd (bvshl {x} {}) {y})", bv(2)),
                    ROp::Sh3add => format!("(bvadd (bvshl {x} {}) {y})", bv(3)),
                    ROp::Divu => format!("(ite (= {y} {zero}) {} (bvudiv {x} {y}))", bv(u64::MAX)),
                    ROp::Remu => format!("(ite (= {y} {zero}) {x} (bvurem {x} {y}))"),
                    ROp::Mulhu => format!(
                        "((_ extract 127 64) (bvmul ((_ zero_extend 64) {x}) ((_ zero_extend 64) {y})))"
                    ),
                    ROp::Mulh => format!(
                        "((_ extract 127 64) (bvmul ((_ sign_extend 64) {x}) ((_ sign_extend 64) {y})))"
                    ),
                    _ => self.atom(t, "(_ BitVec 64)"),
                }
            }
            Tm::Rwop(op, a, b) => {
                let (x, y) = (self.w(a), self.w(b));
                let (lx, ly) = (Self::lo(&x), Self::lo(&y));
                let s5 = format!("(bvand {ly} #x0000001f)");
                match op {
                    RWOp::Addw => Self::sx(format!("(bvadd {lx} {ly})")),
                    RWOp::Subw => Self::sx(format!("(bvsub {lx} {ly})")),
                    RWOp::Mulw => Self::sx(format!("(bvmul {lx} {ly})")),
                    RWOp::Sllw => Self::sx(format!("(bvshl {lx} {s5})")),
                    RWOp::Srlw => Self::sx(format!("(bvlshr {lx} {s5})")),
                    RWOp::Sraw => Self::sx(format!("(bvashr {lx} {s5})")),
                    RWOp::Adduw => format!("(bvadd {} {y})", Self::zx(lx)),
                    _ => self.atom(t, "(_ BitVec 64)"),
                }
            }
            Tm::Uop(op, a) => {
                let x = self.w(a);
                match op {
                    UOp::Sextb => format!("((_ sign_extend 56) ((_ extract 7 0) {x}))"),
                    UOp::Sexth => format!("((_ sign_extend 48) ((_ extract 15 0) {x}))"),
                    UOp::Zexth => format!("((_ zero_extend 48) ((_ extract 15 0) {x}))"),
                    _ => self.atom(t, "(_ BitVec 64)"),
                }
            }
            Tm::Sh(op, a, n) => {
                let x = self.w(a);
                let k = bv(n % 64);
                match op {
                    ShOp::Slli => format!("(bvshl {x} {k})"),
                    ShOp::Srli => format!("(bvlshr {x} {k})"),
                    ShOp::Srai => format!("(bvashr {x} {k})"),
                    _ => self.atom(t, "(_ BitVec 64)"),
                }
            }
            Tm::Shw(op, a, n) => {
                let lx = Self::lo(&self.w(a));
                let k = format!("#x{:08x}", n % 32);
                match op {
                    ShWOp::Slliw => Self::sx(format!("(bvshl {lx} {k})")),
                    ShWOp::Srliw => Self::sx(format!("(bvlshr {lx} {k})")),
                    ShWOp::Sraiw => Self::sx(format!("(bvashr {lx} {k})")),
                    _ => self.atom(t, "(_ BitVec 64)"),
                }
            }
            Tm::B2w(c) => {
                let b = self.b(c);
                format!("(ite {b} {} {})", bv(1), bv(0))
            }
            Tm::Ite(c, a, b) => {
                let k = self.b(c);
                let (x, y) = (self.w(a), self.w(b));
                format!("(ite {k} {x} {y})")
            }
            // a narrow load: an atom of its width, extended as `loadVal` extends it (so
            // `0xffffffff & lbu(m, a)` and `lbu(m, a)` agree)
            Tm::Ld(op, ..) if *op != LdOp::Ld => {
                let (n, signed) = match op {
                    LdOp::Lb => (8, true),
                    LdOp::Lbu => (8, false),
                    LdOp::Lh => (16, true),
                    LdOp::Lhu => (16, false),
                    LdOp::Lw => (32, true),
                    _ => (32, false),
                };
                let a = self.atom(t, &format!("(_ BitVec {n})"));
                let ext = if signed { "sign_extend" } else { "zero_extend" };
                format!("((_ {ext} {}) {a})", 64 - n)
            }
            _ => self.atom(t, "(_ BitVec 64)"),
        }
    }
    fn b(&mut self, t: &P) -> String {
        match &**t {
            Tm::Blit(b) => (if *b { "true" } else { "false" }).into(),
            Tm::Br(op, a, b) => {
                let (x, y) = (self.w(a), self.w(b));
                match op {
                    BrOp::Beq => format!("(= {x} {y})"),
                    BrOp::Bne => format!("(distinct {x} {y})"),
                    BrOp::Blt => format!("(bvslt {x} {y})"),
                    BrOp::Bge => format!("(bvsge {x} {y})"),
                    BrOp::Bltu => format!("(bvult {x} {y})"),
                    BrOp::Bgeu => format!("(bvuge {x} {y})"),
                }
            }
            Tm::Bnot(c) => format!("(not {})", self.b(c)),
            Tm::Ite(c, a, b) => {
                let k = self.b(c);
                let (x, y) = (self.b(a), self.b(b));
                format!("(ite {k} {x} {y})")
            }
            _ => self.atom(t, "Bool"),
        }
    }
}

/// The query that the literals are contradictory, in its own scope.
pub(crate) fn script(lits: &[(P, bool)]) -> String {
    let mut e = Enc::default();
    let asserts: Vec<String> = lits
        .iter()
        .map(|(t, b)| {
            let f = e.b(t);
            if *b {
                format!("(assert {f})")
            } else {
                format!("(assert (not {f}))")
            }
        })
        .collect();
    format!(
        "{}\n{}\n(check-sat)\n",
        e.decls.join("\n"),
        asserts.join("\n")
    )
}

/// One z3 process answering `push`/`check-sat`/`pop` queries.
struct Session {
    child: Child,
    stdin: ChildStdin,
    stdout: BufReader<ChildStdout>,
}

impl Session {
    fn start() -> Option<Session> {
        let z3 = std::env::var("REL_Z3_BIN").unwrap_or_else(|_| "z3".into());
        let mut child = Command::new(z3)
            .args(["-in", "-smt2"])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::null())
            .spawn()
            .ok()?;
        let mut stdin = child.stdin.take()?;
        stdin.write_all(b"(set-logic QF_BV)\n").ok()?;
        let stdout = BufReader::new(child.stdout.take()?);
        Some(Session {
            child,
            stdin,
            stdout,
        })
    }
    fn ask(&mut self, body: &str, timeout: u32) -> Option<String> {
        if let Some(f) = std::env::var_os("REL_SEARCH_SMT_LAST") {
            use std::io::Write;
            if let Ok(mut h) = std::fs::OpenOptions::new()
                .create(true)
                .append(true)
                .open(f)
            {
                let _ = writeln!(h, ";; ----\n{body}");
            }
        }
        self.stdin
            .write_all(
                format!("(push 1)\n(set-option :timeout {timeout})\n{body}(pop 1)\n").as_bytes(),
            )
            .ok()?;
        self.stdin.flush().ok()?;
        let mut line = String::new();
        loop {
            line.clear();
            if self.stdout.read_line(&mut line).ok()? == 0 {
                return None;
            }
            let l = line.trim();
            if l == "sat" || l == "unsat" || l == "unknown" {
                return Some(l.to_string());
            }
        }
    }
}

impl Drop for Session {
    fn drop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

/// The leaves of a term, as the encoding's atoms: variables, memories, loads, `uf`.
fn leaves(t: &P, out: &mut Vec<usize>) {
    match &**t {
        Tm::Var(i) => out.push((*i as usize) << 2),
        Tm::Hv(s, r) => out.push(((*r as usize) << 2) | 1 | (usize::from(*s) << 1)),
        Tm::Lit(_) | Tm::Blit(_) => {}
        Tm::Ld(..) | Tm::Uf(..) | Tm::St(..) | Tm::Mvar(_) => out.push(Rc::as_ptr(t) as usize | 3),
        Tm::Rop(_, a, b) | Tm::Rwop(_, a, b) | Tm::Br(_, a, b) => {
            leaves(a, out);
            leaves(b, out)
        }
        Tm::Uop(_, a) | Tm::Sh(_, a, _) | Tm::Shw(_, a, _) | Tm::B2w(a) | Tm::Bnot(a) => {
            leaves(a, out)
        }
        Tm::Ite(c, a, b) => {
            leaves(c, out);
            leaves(a, out);
            leaves(b, out)
        }
    }
}

/// The literals whose leaves all occur in the last one (the goal), with it: a small core that
/// refutes most branch conditions (`x < 1` against `x ≤ 0`) without the path's hard facts.
fn core(lits: &[(P, bool)]) -> Vec<(P, bool)> {
    let leaf_set = |t: &P| {
        let mut v = Vec::new();
        leaves(t, &mut v);
        v
    };
    let Some(goal) = lits.last() else {
        return Vec::new();
    };
    let g: std::collections::HashSet<usize> = leaf_set(&goal.0).into_iter().collect();
    lits.iter()
        .filter(|(t, _)| leaf_set(t).iter().all(|x| g.contains(x)))
        .cloned()
        .collect()
}

/// The literals connected to the last one by shared leaves (in their order).
fn slice(lits: &[(P, bool)]) -> Vec<(P, bool)> {
    let ls: Vec<Vec<usize>> = lits
        .iter()
        .map(|(t, _)| {
            let mut v = Vec::new();
            leaves(t, &mut v);
            v
        })
        .collect();
    let Some(last) = ls.last() else {
        return Vec::new();
    };
    let mut reach: std::collections::HashSet<usize> = last.iter().copied().collect();
    let mut keep = vec![false; lits.len()];
    keep[lits.len() - 1] = true;
    loop {
        let mut grew = false;
        for (i, l) in ls.iter().enumerate() {
            // (a literal without leaves is a constant: kept)
            if !keep[i] && (l.is_empty() || l.iter().any(|x| reach.contains(x))) {
                keep[i] = true;
                reach.extend(l.iter().copied());
                grew = true;
            }
        }
        if !grew {
            break;
        }
    }
    lits.iter()
        .zip(keep)
        .filter(|(_, k)| *k)
        .map(|(l, _)| l.clone())
        .collect()
}

/// One query to this thread's z3 session (`timeout` ms); `None` when the process died.
fn ask(body: &str, timeout: u32) -> Option<String> {
    SESSION.with(|s| {
        let mut s = s.borrow_mut();
        if s.is_none() {
            *s = Session::start();
        }
        let a = s.as_mut().and_then(|x| x.ask(body, timeout));
        if a.is_none() {
            *s = None; // the process died: start a new one next time
        }
        a
    })
}

thread_local! {
    static SESSION: std::cell::RefCell<Option<Session>> = const { std::cell::RefCell::new(None) };
}

/// The literals are contradictory: the incremental z3 session, and on `unknown` the portfolio
/// race (z3 + Bitwuzla, `super::solve`).
/// A quick attempt: the goal's core, its slice and the whole path, 300 ms each.
pub(crate) fn refutes_quick(lits: &[(P, bool)]) -> bool {
    let small = core(lits);
    if small.len() < lits.len() && ask(&script(&small), 300).as_deref() == Some("unsat") {
        return true;
    }
    let part = slice(lits);
    if part.len() < lits.len()
        && part.len() > small.len()
        && ask(&script(&part), 300).as_deref() == Some("unsat")
    {
        return true;
    }
    ask(&script(lits), 300).as_deref() == Some("unsat")
}

/// The whole path with more time (2 s), then the solvers raced (4 s) on an unknown.
pub(crate) fn refutes_full(lits: &[(P, bool)]) -> bool {
    let body = script(lits);
    let t0 = std::time::Instant::now();
    let ans = ask(&body, 2000);
    let r = match ans.as_deref() {
        Some("unsat") => true,
        Some("sat") => false,
        _ => super::solve(&format!("(set-logic QF_BV)\n{body}"), 4) == "unsat",
    };
    if let Some(d) = std::env::var_os("REL_SEARCH_SLOW") {
        let ms = t0.elapsed().as_millis();
        if ms >= 100 {
            use std::io::Write;
            if let Ok(mut f) = std::fs::OpenOptions::new()
                .create(true)
                .append(true)
                .open(d)
            {
                let _ = writeln!(f, ";; {ms} ms {ans:?} {r}\n{body}");
            }
        }
    }
    r
}
