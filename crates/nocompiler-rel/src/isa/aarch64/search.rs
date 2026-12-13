//! AArch64 data for the ported certificate search (`crate::search`), as Lean's
//! `ISA/AArch64/Rel/Infer.lean`: the branch targets that make loop heads (a `b.cond`'s latch is
//! the comparison before it), the registers an invariant ranges over (x0–x30 and sp, no zero
//! register), the entry registers that are not arguments (x30, sp), signed comparisons among the
//! candidate facts. The symbolic step runs the instruction's `nocompiler_ir` lifting
//! (`search::ir`).

use crate::equivalence::Side as Func;
use crate::search::ir::{Layout, step};
use crate::search::{Isa, Res, Side};
use crate::symbolic::term::{LdOp, P};
use nocompiler_arch::{Flow, Insn};
use nocompiler_core::{Addr, Arch};
use nocompiler_ir::lift::aarch64::{
    flag_c, flag_n, flag_v, flag_z, gpr_offset, lift, sp_offset, vec_offset,
};
use nocompiler_ir::op::IrOp;
use std::collections::BTreeMap;

struct Ins {
    /// `None`: not decoded (a stuck step; no control flow of its own)
    insn: Option<Insn>,
    target: Option<u64>,
    ops: Vec<IrOp>,
}

pub(crate) struct A64 {
    code: BTreeMap<u64, Ins>,
}

/// The slots of the vector registers: Lean's (`vS j i`, Rel/VecDefs.lean), each register as its
/// two 64-bit halves (the layout slot `vL j` is not used).
fn v_slot(j: u8, half: u64) -> usize {
    64 + 17 * j as usize + 1 + half as usize
}

fn slot_of(off: u64) -> Option<(usize, u64, u8)> {
    if off == sp_offset() {
        return Some((31, off, 8));
    }
    if off >= vec_offset(0) && off < vec_offset(31) + 16 {
        let j = ((off - vec_offset(0)) / 16) as u8;
        let half = (off - vec_offset(j)) / 8;
        return Some((v_slot(j, half), vec_offset(j) + 8 * half, 8));
    }
    (0..31u8)
        .find(|&r| {
            let b = gpr_offset(r);
            b <= off && off < b + 8
        })
        .map(|r| (r as usize, gpr_offset(r), 8))
}

fn layout() -> Layout {
    Layout {
        slot_of,
        flags: [
            (flag_n().offset, 32),
            (flag_z().offset, 33),
            (flag_c().offset, 34),
            (flag_v().offset, 35),
        ],
        code_mask: u64::MAX,
    }
}

impl A64 {
    pub(crate) fn new(side: &Func) -> Result<A64, String> {
        let ranges: Vec<(u64, u64)> = std::iter::once((side.entry, side.size))
            .chain(side.callees.iter().map(|c| (c.0, c.1)))
            .collect();
        let inside = |t: u64| ranges.iter().any(|&(a, n)| a <= t && t < a + n);
        let mut code = BTreeMap::new();
        for &(entry, size) in &ranges {
            let start = entry
                .checked_sub(side.base)
                .filter(|n| n % 4 == 0)
                .ok_or("entry is outside the aligned code image")?
                / 4;
            let words = side
                .words
                .get(start as usize..(start + size / 4) as usize)
                .ok_or("function is outside the code image")?;
            for (i, w) in words.iter().enumerate() {
                let pc = entry + 4 * i as u64;
                // an instruction the decoder does not know is a stuck step (the Lean check, with
                // its own decoder, decides the certificate)
                let Some(insn) =
                    nocompiler_arch::decode(&Arch::AArch64, &w.to_le_bytes(), Addr(pc))
                else {
                    code.insert(
                        pc,
                        Ins {
                            insn: None,
                            target: None,
                            ops: vec![],
                        },
                    );
                    continue;
                };
                let target = match insn.flow {
                    Flow::Branch(t) | Flow::CondBranch(t) if inside(t.get()) => Some(t.get()),
                    _ => None,
                };
                let mut l = lift(&insn);
                if matches!(insn.flow, Flow::Call(_)) {
                    // the callee runs here: the link write and the call, not an opaque call's
                    // clobbers
                    l.ops.truncate(2);
                }
                let ops = if l.complete { l.ops } else { vec![] };
                code.insert(
                    pc,
                    Ins {
                        insn: Some(insn),
                        target,
                        ops,
                    },
                );
            }
        }
        Ok(A64 { code })
    }
}

/// The register of a `br xN` (not `x31`).
fn br_reg(i: &Ins) -> Option<usize> {
    let insn = i.insn.as_ref()?;
    if insn.mnemonic != "br" {
        return None;
    }
    match insn.operands().first()? {
        nocompiler_arch::Operand::Reg(r) if r.num < 31 => Some(r.num as usize),
        _ => None,
    }
}

impl Isa for A64 {
    fn nslots(&self) -> usize {
        64 + 17 * 32
    }
    fn sp(&self) -> usize {
        31
    }
    fn in_dom(&self, pc: u64) -> bool {
        self.code.contains_key(&pc)
    }
    fn sym(&self, pc: u64, s: &Side, ld: &dyn Fn(LdOp, &P, &P) -> P) -> Res {
        let Some(i) = self.code.get(&pc) else {
            return Res::Dead;
        };
        if i.ops.is_empty() {
            // `nop` (the linker's relaxation of `adrp` included): the next instruction, as the
            // Lean lowering's `setPc nextPc`
            if i.insn.as_ref().is_some_and(|x| x.mnemonic == "nop") {
                let mut n = s.clone();
                n.pc = Some(pc + 4);
                return Res::Next(n);
            }
            return Res::Stuck;
        }
        match step(
            &layout(),
            &i.ops,
            pc,
            pc + 4,
            s,
            30,
            &|p| self.in_dom(p),
            ld,
        ) {
            // `br xN` the lowering does not resolve: split by value (Lean `jumpRes`)
            Res::Stuck => match br_reg(i) {
                Some(n) => match crate::search::jump::jump_cases(&s.get(n), s) {
                    Some(bs) => Res::Cases(bs),
                    None => Res::Stuck,
                },
                None => Res::Stuck,
            },
            r => r,
        }
    }
    fn pcs(&self) -> Vec<u64> {
        self.code.keys().copied().collect()
    }
    fn next_pc(&self, pc: u64) -> u64 {
        pc + 4
    }
    fn target(&self, pc: u64) -> Option<u64> {
        self.code.get(&pc)?.target
    }
    fn falls(&self, pc: u64) -> bool {
        !self
            .code
            .get(&pc)
            .and_then(|i| i.insn.as_ref())
            .is_some_and(|i| matches!(i.flow, Flow::Branch(_)))
    }
    fn latch(&self, h: u64, pc: u64) -> u64 {
        match self.code.get(&pc).and_then(|i| i.insn.as_ref()) {
            Some(i)
                if matches!(i.flow, Flow::CondBranch(_))
                    && i.mnemonic.starts_with("b.")
                    && h <= pc - 4 =>
            {
                pc - 4
            }
            _ => pc,
        }
    }
    fn inv_regs(&self) -> Vec<usize> {
        (0..32).collect()
    }
    fn arg_regs(&self) -> Vec<usize> {
        (0..8).collect()
    }
    fn entry_var(&self, i: u64) -> bool {
        i < 30
    }
    fn signed_facts(&self) -> bool {
        true
    }
    fn const_needs_w(&self) -> bool {
        true
    }
    fn keep(&self) -> Vec<usize> {
        vec![19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31]
    }
}
