//! RV64 control flow: the static successors of an RV64 instruction and the graph of an
//! `asm::Func`, for the ISA-free algorithms of `checker::cfg`.

use crate::checker::cfg::ControlFlow;
use crate::rv64::asm::Func;
use crate::rv64::isa::{Instr, Target, ZERO};

/// Static successors, in instruction indices. An empty list leaves the function.
pub fn static_successors(i: &Instr, ix: usize) -> Vec<usize> {
    let next = ix + 1;
    match i {
        Instr::Branch {
            target: Target::Local(t),
            ..
        } => vec![*t, next],
        Instr::Jal {
            rd,
            target: Target::Local(t),
        } if *rd == ZERO => vec![*t],
        Instr::Jal { rd, .. } | Instr::CallPair { rd, .. } if *rd == ZERO => vec![],
        Instr::Jalr { .. } | Instr::Unimp => vec![],
        Instr::Ecall => vec![next],
        _ => vec![next],
    }
}

/// Reachable control flow of `function` and its dominator back edges.
pub fn control_flow(function: &Func) -> ControlFlow {
    let n = function.instrs.len();
    ControlFlow::from_successors(
        (0..n)
            .map(|i| {
                static_successors(&function.instrs[i].instr, i)
                    .into_iter()
                    .filter(|t| *t < n)
                    .collect()
            })
            .collect(),
    )
}
