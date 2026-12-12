//! Typed assembly (RISC-V, AArch64, Thumb-2), v0: the checker for safe functions.
//!
//! Without `--prove`, "safe" means "accepted by this crate": the checker is trusted.
//!
//! Layout (Lean names): [`language`] (Typed/Language: annotation syntax, signatures),
//! [`checker`] (Typed/Checker: control flow, point types, transfer, signature preparation,
//! diagnostics, certificate rendering), one module per ISA ([`rv64`], [`a64`], [`thumb`]:
//! Lean ISA/<ISA>/Typed), and the drivers (`target`, `toolchain`, `prove`, `safe_prove`,
//! `ledger`, `link`, `cli`). Integer arithmetic is `nocompiler_logic::integer::checked`.
//!
//! ISA-free shared parts: `language` and `checker` name no RV64 item. A register is
//! `language::Reg`, the number each Lean model uses (Lean's shared `Reg`); names are per target
//! (`target::Target::{parse_reg, reg_name}`, RISC-V ABI names through `rv64::isa::Rv64Reg`).
//! `checker::cfg` works on instruction indices and successor lists; `rv64::cfg` builds them
//! from an RV64 `asm::Func`.

pub mod a64;
pub mod certgen;
pub mod checker;
pub mod cli;
pub mod language;
pub mod ledger;
pub mod link;
pub mod prove;
pub mod rv64;
pub mod safe_prove;
pub mod target;
pub mod thumb;
pub mod toolchain;
