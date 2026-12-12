import Tests.Generated.Caller2A64.Main

/-!
The committed AArch64 multi-region L4 example (default tool-checked image scans, kernel-checked
region proofs): two functions (`inc3`, `mul5`) of `tests/fixtures/l4gen/caller2_a64.elf` replaced in one
file through the shared replacement generator (`A64Isa`). `Tests.Generated` is not a default target;
this import keeps the generated AArch64 multi-region instance checked in `Tests.Rel`.
-/

#print axioms Tests.Generated.Caller2A64.Main.l4_contracts
