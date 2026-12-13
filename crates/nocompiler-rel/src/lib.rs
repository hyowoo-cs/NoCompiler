//! nocompiler-rel: relational (equivalence) checking of machine-code functions (RV64, AArch64,
//! ARMv7E-M), and the generators of the deployment theorems.
//!
//! The command line is `cli::run` (the `nocompiler-rel` binary, and `nocompiler equiv`); the
//! library entries of `nocompiler proof` are [`api`]. Modules follow Lean's `NoCompiler.Rel`
//! and `NoCompiler.Deployment`:
//! - `checker`: the Rust relational checkers (straight-line, DAG, general, bit-vector) and the
//!   precondition read off a typed signature;
//! - `certificate`: the certificate text format, its Lean terms, inference from samples, edits;
//! - `symbolic`, `reorder` (with `reorder::summary`): what Rust recomputes for Lean's
//!   `Rel.Symbolic`, `Rel.Reorder` and `Rel.Summary`;
//! - `equivalence`: the Stage 1 / Stage 2 pipeline and its Lean export;
//! - `composition`: replay bundles and derivation segments;
//! - `deployment`: ELF reading, image binding, scans, replacement theorem generators;
//! - `isa`: per-ISA pipelines (`aarch64`, `armv7em`) and RV64-only pieces (`rv64`);
//! - `smt`, `linalg`: the SMT back end and ℤ/2^64 linear algebra.

pub mod api;
pub(crate) mod certificate;
pub(crate) mod checker;
pub mod cli;
pub(crate) mod composition;
pub(crate) mod deployment;
pub(crate) mod equivalence;
pub(crate) mod isa;
pub(crate) mod linalg;
pub(crate) mod reorder;
pub(crate) mod search;
pub(crate) mod smt;
pub(crate) mod symbolic;
