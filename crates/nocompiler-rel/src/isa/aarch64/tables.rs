//! The jump tables of an AArch64 ELF side as certificate facts (`pre`): for each `br xN` whose
//! table `nocompiler_analysis::jumptable` recovers, one fact per entry and read width,
//! `lbu(M0, ADDR) == V` and `lb(M0, ADDR) == V'` (bytes; `lhu`/`lh`, `lwu`/`lw`, `ld` for wider
//! entries), the values the file holds. The checker turns a read of such a table into a
//! conditional over its entries (`tableLd`) and the jump into cases (`jumpCases`).
//!
//! The facts are a precondition of the theorem (the entry memory holds the table), not a
//! consequence of the binding: a deployed proof lists them with the certificate's other facts.

use crate::equivalence::Side;
use nocompiler_core::{Addr, Arch, Caps};

/// The `pre` lines (certificate notation) of the side's jump tables; none for a side without an
/// ELF file or without a recovered table.
pub(crate) fn table_pre(side: &Side) -> Vec<String> {
    if side.elf.is_empty() || side.words.is_empty() {
        return vec![];
    }
    let Ok(data) = std::fs::read(&side.elf) else {
        return vec![];
    };
    let Ok(obj) = nocompiler_format::load(&data, &nocompiler_format::LoadOptions::default()) else {
        return vec![];
    };
    let Some(text) = obj
        .sections
        .iter()
        .find(|s| s.name == ".text")
        .map(|s| s.range)
    else {
        return vec![];
    };
    let mut insns = Vec::new();
    for (i, w) in side.words.iter().enumerate() {
        let pc = side.base + 4 * i as u64;
        let Some(insn) = nocompiler_arch::decode(&Arch::AArch64, &w.to_le_bytes(), Addr(pc)) else {
            insns.clear();
            continue;
        };
        insns.push(insn);
    }
    let mut out = Vec::new();
    for k in 0..insns.len() {
        if !matches!(insns[k].flow, nocompiler_arch::Flow::IndirectBranch) {
            continue;
        }
        let Some(t) = nocompiler_analysis::jumptable::recover(
            &insns[..=k],
            &obj.memory,
            text,
            &Caps::default(),
            4,
        ) else {
            continue;
        };
        out.extend(facts(
            &obj.memory,
            t.table.get(),
            t.entry_size,
            t.targets.len(),
        ));
    }
    out.dedup();
    out
}

/// The facts of `n` entries of `size` bytes from `table`.
fn facts(mem: &nocompiler_core::MemoryMap, table: u64, size: u64, n: usize) -> Vec<String> {
    let ops: &[(&str, bool)] = match size {
        1 => &[("lbu", false), ("lb", true)],
        2 => &[("lhu", false), ("lh", true)],
        4 => &[("lwu", false), ("lw", true)],
        8 => &[("ld", false)],
        _ => return vec![],
    };
    let mut out = Vec::new();
    for j in 0..n as u64 {
        let a = table + j * size;
        let Ok(bytes) = mem.read(Addr(a), size) else {
            return vec![];
        };
        let raw = bytes
            .iter()
            .rev()
            .fold(0u64, |acc, b| (acc << 8) | u64::from(*b));
        for &(op, signed) in ops {
            let bits = 8 * size as u32;
            let v = if signed && bits < 64 {
                (((raw << (64 - bits)) as i64) >> (64 - bits)) as u64
            } else {
                raw
            };
            out.push(format!("{op}(M0, {a:#x}) == {v:#x}"));
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use nocompiler_core::AddrRange;

    #[test]
    fn entries_signed_and_unsigned() {
        let mut m = nocompiler_core::MemoryMap::new();
        m.add(
            nocompiler_core::Segment::new(
                AddrRange::new(Addr(0x100), Addr(0x104)).unwrap(),
                nocompiler_core::Perms::new(true, false, false),
                "r",
                0,
                vec![0, 2, 0xfe, 6],
            )
            .unwrap(),
        );
        let f = facts(&m, 0x100, 1, 3);
        assert_eq!(
            f,
            vec![
                "lbu(M0, 0x100) == 0x0",
                "lb(M0, 0x100) == 0x0",
                "lbu(M0, 0x101) == 0x2",
                "lb(M0, 0x101) == 0x2",
                "lbu(M0, 0x102) == 0xfe",
                "lb(M0, 0x102) == 0xfffffffffffffffe",
            ]
        );
        assert!(facts(&m, 0x100, 1, 5).is_empty());
    }
}
