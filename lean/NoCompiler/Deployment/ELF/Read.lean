/-!
# Byte reads without copying

`ByteArray.data` is a structure projection, but in compiled code it builds a fresh `Array UInt8`
of the whole byte array (`lean_byte_array_data`). A definition that reads one byte as
`bytes.data[i]?` therefore copies the whole file per read: 8 ms per read of an 8 MiB shared library.
The functions below read in place (`lean_byte_array_get`, which gives 0 out of range) and are equal
to the `data` forms, so statements stay in terms of `bytes.data[i]?`.
-/
namespace NoCompiler.Deployment.ELF

/-- The byte at `i`, or 0 out of range, read in place. -/
@[inline] def byteAt (bytes : ByteArray) (i : Nat) : UInt8 := bytes.get! i

/-- The byte at `i`, if any, read in place. -/
@[inline] def byteAt? (bytes : ByteArray) (i : Nat) : Option UInt8 :=
  if i < bytes.size then some (bytes.get! i) else none

theorem byteAt_eq (bytes : ByteArray) (i : Nat) : byteAt bytes i = bytes.data[i]?.getD 0 := by
  rcases bytes with ⟨d⟩
  simp only [byteAt, ByteArray.get!]
  rw [getElem!_def]
  rfl

theorem byteAt?_eq (bytes : ByteArray) (i : Nat) : byteAt? bytes i = bytes.data[i]? := by
  rcases bytes with ⟨d⟩
  simp only [byteAt?, ByteArray.size, ByteArray.get!]
  split <;> rename_i h
  · simp [h]
  · simp [h]

end NoCompiler.Deployment.ELF
