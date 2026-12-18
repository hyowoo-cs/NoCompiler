//! The precondition of a straight-line check, read off a `#:` typed signature (the one the
//! memory-safety checker reads, docs/reference/syntax.md) instead of command-line flags:
//!
//! * **regions**: each byte capability `p ↦ bytes[n]` whose base is an `in` register's
//!   `int(p)` (plus a constant) is a region of that register; a writable one misses every
//!   other capability, and no capability meets the stack (the signature's meaning,
//!   `Separated`);
//! * **input ranges**: a field `{k: int(f)}` with `0 ≤ f` and `f < N` (or `f ≤ M`) among the
//!   entry `where` facts makes the 8-byte word at `register + offset + k` at most `N − 1`.
//!
//! Example (five 51-bit limbs with headroom, the Fiat-Crypto loose bound):
//!
//! ```text
//! #: fn mul25519 [o, a, b, x0, x1, x2, x3, x4, y0, y1, y2, y3, y4]
//! #:   in     a0: int(o), a1: int(a), a2: int(b)
//! #:   borrow o ↦ bytes[40] rw
//! #:   borrow a ↦ bytes[40] ro {0: int(x0), 8: int(x1), 16: int(x2), 24: int(x3), 32: int(x4)}
//! #:   borrow b ↦ bytes[40] ro {0: int(y0), 8: int(y1), 16: int(y2), 24: int(y3), 32: int(y4)}
//! #:   where  0 ≤ x0 < 0x1a666666666664, …
//! ```
//!
//! Nothing here is trusted: the Rust checker is not, and the Lean side states the regions and
//! ranges it assumes in its theorem.

use nocompiler_logic::integer::checked::formula::Formula;
use nocompiler_logic::integer::checked::lin::{Lin, Var};
use nocompiler_typed::language::sig::{CapKind, Sig};
use nocompiler_typed::language::syntax::Mode;
use std::collections::HashMap;

#[derive(Clone, Debug, Default)]
pub struct SigPre {
    /// Byte capabilities: entry register, offset from it, length, writable.
    pub regions: Vec<(u8, u64, u64, bool)>,
    /// Inclusive upper bounds of the 8-byte input words at `register + offset`.
    pub bounds: HashMap<(u8, u64), u128>,
}

impl SigPre {
    /// The regions a byte range `[off, off + w)` from register `r` lies in.
    fn region_of(&self, r: u8, off: u64, w: u64) -> Option<&(u8, u64, u64, bool)> {
        self.regions.iter().find(|&&(rr, o, n, _)| {
            rr == r
                && off >= o
                && off
                    .checked_add(w)
                    .zip(o.checked_add(n))
                    .is_some_and(|(access, region)| access <= region)
        })
    }
    /// Do the `wa` bytes at register `ra` + `oa` and the `wb` bytes at `rb` + `ob` miss each
    /// other, by the signature? (Both inside capabilities of distinct registers, one of them
    /// writable; or one on the stack, `sp` below its entry value, the other in a capability.)
    pub fn disjoint(&self, ra: u8, oa: u64, wa: u64, rb: u8, ob: u64, wb: u64) -> bool {
        if ra == rb {
            return false;
        }
        let below_sp = |o: u64, w: u64| {
            (o as i64) < 0 && (o as i64).checked_add(w as i64).is_some_and(|e| e <= 0)
        };
        match (ra, rb) {
            (2, _) => below_sp(oa, wa) && self.region_of(rb, ob, wb).is_some(),
            (_, 2) => below_sp(ob, wb) && self.region_of(ra, oa, wa).is_some(),
            _ => match (self.region_of(ra, oa, wa), self.region_of(rb, ob, wb)) {
                (Some(x), Some(y)) => x.3 || y.3,
                _ => false,
            },
        }
    }
    /// The bound of the 8-byte input word at register `r` + `off`, if the signature gives one.
    pub fn bound(&self, r: u8, off: u64) -> Option<u128> {
        self.bounds.get(&(r, off)).copied()
    }
}

/// `x` when the expression is `x + c` (coefficient 1).
fn var_plus(e: &Lin) -> Option<(Var, i128)> {
    match e.terms.iter().collect::<Vec<_>>().as_slice() {
        [(v, 1)] => Some((**v, e.konst)),
        _ => None,
    }
}

fn flatten(f: &Formula, out: &mut Vec<Formula>) {
    match f {
        Formula::And(fs) => fs.iter().for_each(|g| flatten(g, out)),
        g => out.push(g.clone()),
    }
}

/// Lower and upper bounds of each variable that the facts state directly (`v + c ≥ 0`,
/// `−v + c ≥ 0`).
fn var_bounds(pre: &[Formula]) -> (HashMap<Var, i128>, HashMap<Var, i128>) {
    let mut facts = Vec::new();
    for f in pre {
        flatten(f, &mut facts);
    }
    let (mut lo, mut hi): (HashMap<Var, i128>, HashMap<Var, i128>) = Default::default();
    for f in &facts {
        if let Formula::Ge(e) = f {
            if let [(v, k)] = e.terms.iter().collect::<Vec<_>>().as_slice() {
                match **k {
                    1 => {
                        let b = -e.konst; // v ≥ −c
                        let x = lo.entry(**v).or_insert(b);
                        *x = (*x).max(b);
                    }
                    -1 => {
                        let b = e.konst; // v ≤ c
                        let x = hi.entry(**v).or_insert(b);
                        *x = (*x).min(b);
                    }
                    _ => {}
                }
            }
        }
    }
    (lo, hi)
}

/// The precondition from a resolved signature.
pub fn of_sig(s: &Sig) -> SigPre {
    let mut out = SigPre::default();
    // the variable each `in` register holds exactly
    let mut reg_of: HashMap<Var, u8> = HashMap::new();
    for (r, e) in &s.ins {
        if let Some((v, 0)) = var_plus(e) {
            reg_of.entry(v).or_insert(r.0);
        }
    }
    let (lo, hi) = var_bounds(&s.pre);
    for c in s.borrow.iter().chain(&s.take) {
        if c.guard != Formula::True {
            continue;
        }
        let CapKind::Bytes {
            base,
            len,
            mode,
            fields,
            ..
        } = &c.kind
        else {
            continue;
        };
        let (Some((p, off)), true) = (var_plus(base), len.terms.is_empty()) else {
            continue;
        };
        let Some(&r) = reg_of.get(&p) else { continue };
        if off < 0 || len.konst <= 0 {
            continue;
        }
        let (off, n) = (off as u64, len.konst as u64);
        out.regions.push((r, off, n, *mode == Mode::Rw));
        for (k, e) in fields {
            let Some((f, c)) = var_plus(e) else { continue };
            // the word is f + c modulo 2^64: exactly f + c when 0 ≤ f + c ≤ hi + c < 2^64
            if let (Some(&l), Some(&h)) = (lo.get(&f), hi.get(&f)) {
                if l + c >= 0 && h + c < (1i128 << 64) && *k >= 0 {
                    out.bounds.insert((r, off + *k as u64), (h + c) as u128);
                }
            }
        }
    }
    out
}

/// Read the signature of function `name` (or of the only/first one) from an assembly file.
pub fn from_asm(src: &str, name: Option<&str>) -> Result<SigPre, String> {
    Ok(of_sig(&sig_asm(src, name)?))
}

/// The upper bound an AArch64 signature's precondition gives the value an `in` register holds at entry (`in xR:
/// int(v)` with `v ≤ K` among the `where` facts): a candidate, which the checker verifies
/// against the signature (the approximate checker's `typedOk`).
pub fn reg_bound_asm(src: &str, name: Option<&str>, r: u8) -> Option<u128> {
    let (s, v) = sig_reg_var(src, name, r)?;
    let (_, hi) = var_bounds(&s.pre);
    let h = *hi.get(&v)?;
    (h >= 0).then_some(h as u128)
}

/// The largest power of two the left signature's precondition says divides the value of
/// register `r` (an `in` register bound to a bare variable): `where 4 | n` gives 4. A candidate:
/// the Lean check proves the signature entails it (`typedOk`).
pub fn reg_dvd_asm(src: &str, name: Option<&str>, r: u8) -> Option<u64> {
    let (s, v) = sig_reg_var(src, name, r)?;
    let mut facts = Vec::new();
    for f in &s.pre {
        flatten(f, &mut facts);
    }
    facts
        .iter()
        .filter_map(|f| match f {
            Formula::Dvd(k, e)
                if *k > 1
                    && e.konst == 0
                    && matches!(e.terms.iter().collect::<Vec<_>>().as_slice(),
                                [(w, c)] if **w == v && (**c == 1 || **c == -1)) =>
            {
                // the power of two in k
                Some(1u64 << (*k as u128).trailing_zeros().min(32))
            }
            _ => None,
        })
        .filter(|&p| p > 1)
        .max()
}

/// The `in` register holding the base of the signature's borrowed region `name` (`in x0:
/// int(ρ)`, `borrow ρ ↦ bytes[…]`): the array an FP refinement type `ρ: f32[lo, hi]` is about.
pub fn region_reg_asm(src: &str, name: Option<&str>, region: &str) -> Option<u8> {
    use nocompiler_typed::language::syntax::SCapKind;
    let prog = nocompiler_typed::a64::parse::parse(src).ok()?;
    let (ss, _) = match name {
        Some(n) => prog.sigs.iter().find(|(s, _)| s.name == n)?,
        None => prog.sigs.first()?,
    };
    ss.borrow.iter().find(
        |c| matches!(&c.kind, SCapKind::Bytes { base, .. } if base.as_var() == Some(region)),
    )?;
    ss.ins
        .iter()
        .find(|t| t.expr.as_ref().and_then(|e| e.as_var()) == Some(region))
        .map(|t| t.reg.0)
}

/// The left signature (AArch64) and the variable an `in` register is bound to (with offset 0).
fn sig_reg_var(src: &str, name: Option<&str>, r: u8) -> Option<(Sig, Var)> {
    // the AArch64 front end (the RISC-V one does not read AArch64 instructions)
    let prog = nocompiler_typed::a64::parse::parse(src).ok()?;
    let (ss, line) = match name {
        Some(n) => prog.sigs.iter().find(|(s, _)| s.name == n)?,
        None => prog.sigs.first()?,
    };
    let mut names = nocompiler_logic::integer::checked::lin::Names::default();
    let s = nocompiler_typed::language::sig::resolve_for(
        ss,
        *line,
        &mut names,
        &Default::default(),
        nocompiler_typed::target::Target::Aarch64,
    )
    .ok()?;
    let (v, c) = s
        .ins
        .iter()
        .find(|(rr, _)| rr.0 == r)
        .and_then(|(_, e)| var_plus(e))?;
    (c == 0).then_some((s, v))
}

fn sig_asm(src: &str, name: Option<&str>) -> Result<Sig, String> {
    let prog = nocompiler_typed::rv64::asm::parse(src).map_err(|e| format!("{e:?}"))?;
    let (ss, line) = match name {
        Some(n) => prog
            .sigs
            .iter()
            .find(|(s, _)| s.name == n)
            .ok_or(format!("no signature for {n}"))?,
        None => prog.sigs.first().ok_or("no signature")?,
    };
    let mut names = nocompiler_logic::integer::checked::lin::Names::default();
    nocompiler_typed::language::sig::resolve(ss, *line, &mut names)
}

#[cfg(test)]
mod reg_bound_tests {
    /// `in x2: int(n)` with `n ≤ 256` (examples/equivalence/a64/fp_typed_l.s)
    #[test]
    fn dotf_bound() {
        let src = std::fs::read_to_string(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../../examples/equivalence/a64/fp_typed_l.s"
        ))
        .unwrap();
        assert_eq!(super::reg_bound_asm(&src, Some("dotf"), 2), Some(256));
        assert_eq!(super::reg_bound_asm(&src, Some("dotf"), 0), None);
    }
}
