//! Registers in the type language: the register number as each ISA's Lean model numbers it
//! (Lean's shared `NoCompiler.Reg`). The number carries no ISA: names are per target
//! (`target::Target::{parse_reg, reg_name}`, and `rv64::isa::Rv64Reg` for the RISC-V ABI
//! names and callee-saved sets the RV64 checker uses).

/// A register number: x0–x31 on RV64, x0–x30 and sp = 31 on AArch64, r0–r15 on Thumb.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Reg(pub u8);
