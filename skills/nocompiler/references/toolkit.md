# Binary analysis toolkit: `nocompiler analyze`

Read this to inspect a binary: find functions, disassemble, decompile, diff two builds, or keep
notes on an investigation. The manual is [docs/toolkit/README.md](../../../docs/toolkit/README.md).
Check flags with `nocompiler analyze COMMAND --help`.

The toolkit is a development aid. Nothing it computes is an input to a proof, and its output never
counts as verification evidence. Use `safe` and `equiv` for evidence.

## Commands

A TARGET is an address (`0x401000`), a symbol name, or `all` where supported. Most commands take
`--json`. Exit codes: 0 success, 1 nothing found, 2 bad usage, 3 bad input.

```sh
nocompiler analyze info FILE                 # container, architecture, entry, loader warnings
nocompiler analyze funcs FILE [--no-scan]    # recovered functions and their evidence
nocompiler analyze disasm FILE TARGET
nocompiler analyze xrefs FILE TARGET [--from]
nocompiler analyze decompile FILE TARGET     # pseudo-C
nocompiler analyze emulate FILE TARGET [ARGS...]
nocompiler analyze diff OLD NEW [--all]      # functions matched by instruction shape
nocompiler analyze query FILE 'functions where insns > 100 and name ~ "crypt"'
```

Also: `sections`, `symbols`, `imports`, `exports`, `strings`, `stats`, `shapes`, `vtables`,
`classes`, `sig`, `batch`, `repl`, `overlay`, `archive`, `bun`.

- Loaders: ELF, PE/COFF, Mach-O, raw images (`--base ADDR --arch NAME`). Decoders: x86-64, AArch64,
  ARM32, Thumb-2, and SLEIGH specifications.
- Every fact carries a strength: `asserted` (a note), `proven` (stated by the file), `inferred`
  (implied by the code), `heuristic` (a pattern). `--no-scan` drops the heuristic layer.
- An unresolved jump table leaves the function marked incomplete. Treat it as unknown.
- `--budget SECONDS` and `--limit N` stop early; JSON output then reports `truncation`.

## Notes, patches and projects

```sh
nocompiler analyze notes prog name 0x400144 parse_header
nocompiler analyze patch prog record 0x401234 --asm "nop" -o fix.nocompiler-patch
nocompiler analyze patch prog apply fix.nocompiler-patch -o prog.patched
nocompiler analyze project new prog --name parser
```

- Notes go to `prog.nocompiler`. Merge it in git with `*.nocompiler merge=union`.
- Patches keep their length and apply all or nothing. A patched binary still needs `equiv prove`
  against the original before you claim anything about it ([equiv.md](equiv.md)).
- Projects record a binary by path and content, with tasks and findings shared between people and
  agents ([projects](../../../docs/toolkit/README.md#6-projects)).

## Use it in the verification workflows

- Locate the function and its address range before extracting it ([optimize.md](optimize.md)).
- Diff the original and patched files to confirm that only the intended region changed. The
  replacement route re-checks this itself, and only its check counts.
- Decompiled C helps you read the code. Do not derive a specification from it for an
  original-vs-candidate proof.
