"""Negative controls for the induction checker after ELF identity validation."""
import contextlib
import io
import sys
import unittest
from types import SimpleNamespace

from function import HASHES, program, verify


class Mutations(unittest.TestCase):
    def reject(self, pc, op, args, expected):
        # Change one instruction after disassembly, so digest checks alone
        # cannot cause a false pass.
        mutated = dict(candidate)
        mutated[pc] = SimpleNamespace(mnemonic=op, op_str=args)
        with contextlib.redirect_stdout(io.StringIO()):
            with self.assertRaisesRegex((ValueError, RuntimeError), expected):
                verify(original, mutated)

    def test_bias(self):
        self.reject(0x103e0, "sub", "w1, w8, #2", "input1 rounded: sat")

    def test_back_edge(self):
        self.reject(0x1049c, "b.eq", "#0x103f8", "return and induction: sat")

    def test_store(self):
        self.reject(0x10494, "strb", "w16, [x4], #1", "stored byte: sat")

    def test_entry(self):
        self.reject(0x103a4, "b.lt", "#0x104a0", "entry and empty return: sat")

    def test_return(self):
        self.reject(0x104a0, "ret", "x29", "unexpected return register")


if __name__ == "__main__":
    original = program(sys.argv[1], HASHES[0])
    candidate = program(sys.argv[2], HASHES[1])
    unittest.main(argv=sys.argv[:1])
