import Tests.Generated.Caller2.Main

/-!
The committed multi-region L4 example (docs/specification/replacement.md) in the default build: two
functions of `tests/fixtures/l4gen/caller2.elf` replaced in one file, `inc3` by the hand-written region
equivalence `Tests.Rel.Caller2Hand.Inc3.eq`, `mul5` by the region checks. The generated instances
(`Tests.Generated`) are not a default target; this import keeps them checked.
-/

#print axioms Tests.Generated.Caller2.Main.l4_contracts
#print axioms Tests.Rel.Caller2Hand.Inc3.eq
