# Proving erasure at a Thumb handoff

Use [Erasure](../../lean/NoCompiler/ISA/Thumb/Rel/Erasure.lean) when a
routine transfers control to another component. Choose the first instruction
outside the routine as the observation point. An old stack frame can contain
sensitive bytes even after SP changes, so describe the observed addresses
explicitly.

## State the claim

* Define `inside` and the step relation for the code and permission map.
* Specify an entry predicate and a relation on pairs of entries. Require
  agreement on public inputs and let the secret bytes differ.
* Select the register and byte predicates of `Erasure.Observation`.
  `Observation.Agree` always compares the exit PCs. It also compares
  `State.reg` and memory at every selected register and address.

## Prove the result

Use `Erasure.of_post` to derive `Noninterference` from three obligations.

1. Every admitted entry reaches a first exit satisfying the postcondition
   without getting stuck. Use `Core.Exec` to cover all executions.
2. Each related pair consists of two admitted entries.
3. For any related entries, their respective postconditions imply agreement
   of the observations.

For zeroization, require each target byte to equal zero in the postcondition.
Equality between two runs alone permits a shared nonzero value. For registers
that carry public arguments, prove that the final values are functions of
the agreed inputs.

To connect an earlier control-flow graph to the proof, use
[Instr.direct and Step.direct](../../lean/NoCompiler/ISA/Thumb/Model/Successors.lean).
Given a successful step, the decoded instruction, its computed successor
list and the branch IT condition, `Step.direct` proves membership of the
actual next PC. Indirect targets and returns require separate evidence.
Graph closure alone does not prove termination, protection of saved return
addresses, or independence of the inputs.

Only the selected terminal observations are covered. Flags, timing,
intermediate accesses and hardware state outside the model need separate
claims.
