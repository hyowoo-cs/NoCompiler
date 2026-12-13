//! The AArch64 extension layer's integer vector multiply by element
//! (`lean/isa/aarch64/NoCompiler/ISA/AArch64/Ext/MulElem.lean`, docs/implementation/isa.md) against
//! independent implementations, as `a64_dotprod.rs` does for dot product:
//!
//! * semantics: QEMU user mode (`-cpu max` and `-cpu cortex-a76`) runs a static program that loads
//!   all 32 vector registers from a table, executes one instruction, and writes all 32 back; the
//!   Lean extension's `Ext.exec` (`a64exec extexec`) must give the same 32 registers, case by case.
//!   Every encoding variant: `mul`/`mla`/`mls` (`.4h`/`.8h`/`.2s`/`.4s`), `smull`/`umull`/`smlal`/
//!   `umlal`/`smlsl`/`umlsl` and their `2` forms (`.4s` from `.h`, `.2d` from `.s`), every element
//!   index (0 to 7 for `.h`, 0 to 3 for `.s`), register numbers 0 to 31 (`Vm` 0 to 15 for `.h`,
//!   the extremes and aliased registers forced), lanes at the signed and unsigned extremes;
//! * decoding: each variant's text is encoded by `llvm-mc`; upstream's decoder must not decode the
//!   word (`extdecode` answers `up` otherwise), the extension's must, and its printed text must be
//!   the variant's. Every single-bit flip of those words is disassembled by LLVM: a word LLVM reads
//!   as one of these instructions must decode as the same text, and any other word must not
//!   decode as multiply by element;
//! * the test has teeth: the driver's `extmut` mutants (signedness of the long forms flipped, the
//!   next element of `Vm`, the `2` forms reading the low half, the 64-bit forms keeping the upper
//!   half of `Vd`) must each disagree with QEMU.
//!
//! Needs clang, ld.lld, llvm-mc, qemu-aarch64(-static) and lake; prints SKIPPED without them (fails
//! instead with NOCOMPILER_REQUIRE_ORACLES=1).

mod oracle;

use std::collections::{BTreeMap, BTreeSet};
use std::io::{BufRead, BufReader, Write};
use std::path::{Path, PathBuf};
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};

/// QEMU user mode for AArch64 (see `oracle::qemu_aarch64`), looked up once.
fn qemu() -> Option<&'static str> {
    static Q: std::sync::OnceLock<Option<String>> = std::sync::OnceLock::new();
    Q.get_or_init(oracle::qemu_aarch64).as_deref()
}
const MATTR: &str = "+v8.4a,+dotprod,+crc,+lse,+rcpc,+fp-armv8,+neon,+aes,+sha2";

fn have(tool: &str) -> bool {
    Command::new(tool)
        .arg("--version")
        .output()
        .is_ok_and(|o| o.status.success())
}

fn root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..")
}

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
    fn below(&mut self, n: u64) -> u64 {
        self.next() % n.max(1)
    }
}

/// `lean/.lake/build/bin/a64exec`, built; `None` without the tools. Built once per test
/// binary: the tests run in parallel, and two `lake build`s of one workspace at once fail.
fn setup() -> Option<PathBuf> {
    static BIN: std::sync::OnceLock<Option<PathBuf>> = std::sync::OnceLock::new();
    BIN.get_or_init(build_a64exec).clone()
}

fn build_a64exec() -> Option<PathBuf> {
    let lean = root().join("lean");
    for t in ["clang", "ld.lld", "llvm-mc", "lake"] {
        if !have(t) {
            return None;
        }
    }
    if qemu().is_none() || !lean.join(".lake/build").exists() {
        return None;
    }
    let built = Command::new("lake")
        .args(["build", "a64exec"])
        .current_dir(&lean)
        .output()
        .expect("lake runs");
    assert!(
        built.status.success(),
        "lake build a64exec failed:\n{}\n{}",
        String::from_utf8_lossy(&built.stdout),
        String::from_utf8_lossy(&built.stderr)
    );
    Some(lean.join(".lake/build/bin/a64exec"))
}

struct Driver {
    child: Child,
    stdin: ChildStdin,
    out: BufReader<ChildStdout>,
}

impl Driver {
    fn start(bin: &Path) -> Driver {
        let mut child = Command::new(bin)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .expect("a64exec");
        let stdin = child.stdin.take().unwrap();
        let out = BufReader::new(child.stdout.take().unwrap());
        Driver { child, stdin, out }
    }
    fn send(&mut self, l: &str) {
        writeln!(self.stdin, "{l}").unwrap();
    }
    fn ask(&mut self, l: &str) -> String {
        self.send(l);
        self.stdin.flush().unwrap();
        let mut s = String::new();
        self.out.read_line(&mut s).unwrap();
        assert!(
            !s.starts_with("error") && !s.is_empty(),
            "a64exec: {s} (after {l})"
        );
        s.trim().to_string()
    }
    fn quit(mut self) {
        let _ = writeln!(self.stdin, "quit");
        let _ = self.stdin.flush();
        let _ = self.child.wait();
    }
}

/// One variant: the instruction's text.
#[derive(Clone, Debug)]
struct Variant {
    text: String,
}

/// `op` is `mul`, `mla`, `mls` or a long form's base (`smull`, `umlal`, …); `wide`: `.s` elements;
/// `regs`: `(d, n, m)`.
fn variant(op: &str, long: bool, q: bool, wide: bool, index: u8, regs: (u8, u8, u8)) -> Variant {
    let (rd, rn, rm) = regs;
    let et = if wide { "s" } else { "h" };
    let nt = match (wide, q) {
        (false, false) => "4h",
        (false, true) => "8h",
        (true, false) => "2s",
        (true, true) => "4s",
    };
    let dt = match (long, wide) {
        (true, false) => "4s",
        (true, true) => "2d",
        (false, _) => nt,
    };
    let op = if long && q {
        format!("{op}2")
    } else {
        op.to_string()
    };
    Variant {
        text: format!("{op} v{rd}.{dt}, v{rn}.{nt}, v{rm}.{et}[{index}]"),
    }
}

const OPS: [(&str, bool); 9] = [
    ("mul", false),
    ("mla", false),
    ("mls", false),
    ("smull", true),
    ("umull", true),
    ("smlal", true),
    ("umlal", true),
    ("smlsl", true),
    ("umlsl", true),
];

/// Every form and element index, each with registers at the extremes and aliased, and random ones.
fn variants(rng: &mut Rng, per_form: usize) -> Vec<Variant> {
    let mut out = Vec::new();
    for (op, long) in OPS {
        for q in [false, true] {
            for wide in [false, true] {
                let (nidx, mmax) = if wide { (4u8, 32u8) } else { (8, 16) };
                for index in 0..nidx {
                    let top = mmax - 1;
                    let fixed = [
                        (0, 0, 0),
                        (31, 31, top),
                        (31, 0, top),
                        (5, 5, 9),
                        (7, 12, 7),
                        (30, 31, 0),
                    ];
                    for (rd, rn, rm) in fixed {
                        out.push(variant(op, long, q, wide, index, (rd, rn, rm)));
                    }
                    for _ in fixed.len()..per_form {
                        let (rd, rn) = (rng.below(32) as u8, rng.below(32) as u8);
                        let rm = rng.below(mmax as u64) as u8;
                        out.push(variant(op, long, q, wide, index, (rd, rn, rm)));
                    }
                }
            }
        }
    }
    out
}

/// `llvm-mc`'s encoding of each line (`None`: rejected).
fn assemble(lines: &[String]) -> Vec<Option<u32>> {
    let mut child = Command::new("llvm-mc")
        .args([
            "--triple=aarch64",
            "-show-encoding",
            &format!("-mattr={MATTR}"),
        ])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("llvm-mc");
    {
        let mut i = child.stdin.take().unwrap();
        for l in lines {
            writeln!(i, "{l}").unwrap();
        }
    }
    let out = child.wait_with_output().unwrap();
    let bad: BTreeSet<usize> = String::from_utf8_lossy(&out.stderr)
        .lines()
        .filter(|l| l.contains(": error:"))
        .filter_map(|l| l.split(':').nth(1)?.parse().ok())
        .collect();
    let mut encs = String::from_utf8_lossy(&out.stdout)
        .lines()
        .filter_map(|l| {
            let e = l.split("encoding: [").nth(1)?.split(']').next()?;
            let b: Vec<u8> = e
                .split(',')
                .map(|t| u8::from_str_radix(t.trim().trim_start_matches("0x"), 16))
                .collect::<Result<_, _>>()
                .ok()?;
            Some(u32::from_le_bytes(b.try_into().ok()?))
        })
        .collect::<Vec<_>>()
        .into_iter();
    (1..=lines.len())
        .map(|n| if bad.contains(&n) { None } else { encs.next() })
        .collect()
}

/// LLVM's disassembly of each word (`None`: not an instruction).
fn disassemble(words: &[u32]) -> Vec<Option<String>> {
    let mut child = Command::new("llvm-mc")
        .args([
            "--disassemble",
            "-triple=aarch64",
            &format!("-mattr={MATTR}"),
        ])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("llvm-mc");
    {
        let mut i = child.stdin.take().unwrap();
        for w in words {
            let b = w.to_le_bytes();
            writeln!(i, "{:#04x} {:#04x} {:#04x} {:#04x}", b[0], b[1], b[2], b[3]).unwrap();
        }
    }
    let out = child.wait_with_output().unwrap();
    let bad: BTreeSet<usize> = String::from_utf8_lossy(&out.stderr)
        .lines()
        .filter(|l| l.contains("invalid instruction encoding"))
        .filter_map(|l| l.split(':').nth(1)?.parse().ok())
        .collect();
    let mut texts = String::from_utf8_lossy(&out.stdout)
        .lines()
        .filter(|l| l.starts_with('\t') && !l.trim_start().starts_with('.'))
        .map(|l| l.split_whitespace().collect::<Vec<_>>().join(" "))
        .collect::<Vec<_>>()
        .into_iter();
    (1..=words.len())
        .map(|n| if bad.contains(&n) { None } else { texts.next() })
        .collect()
}

/// The 32 vector registers of a case, little-endian 128-bit values.
type Regs = [u128; 32];

/// Register contents that exercise the semantics: random bytes, the signed and unsigned extremes
/// of 16- and 32-bit lanes, all ones.
fn random_regs(rng: &mut Rng) -> Regs {
    let mut r = [0u128; 32];
    for v in r.iter_mut() {
        let rand = (rng.next() as u128) << 64 | rng.next() as u128;
        *v = match rng.below(8) {
            0 => 0x8000_8000_8000_8000_8000_8000_8000_8000,
            1 => 0x7fff_7fff_7fff_7fff_7fff_7fff_7fff_7fff,
            2 => u128::MAX,
            3 => 0x8000_0000_7fff_ffff_8000_0000_7fff_ffff,
            4 => {
                let lane = |x: u64| [0u128, 1, 0x7fff, 0x8000, 0xffff][(x % 5) as usize];
                (0..8).fold(0, |a, k| a | lane(rng.next()) << (16 * k))
            }
            _ => rand,
        };
    }
    r
}

/// Runs the cases on QEMU (`cpu`): all 32 registers after each case's instruction.
fn qemu_run(tmp: &Path, cpu: &str, words: &[u32], ins: &[Regs]) -> Vec<Regs> {
    let mut s = String::from(
        "\t.text\n\t.globl _start\n_start:\n\tadrp x19, inbuf\n\tadd x19, x19, :lo12:inbuf\n\
         \tadrp x20, outbuf\n\tadd x20, x20, :lo12:outbuf\n",
    );
    let ld = |s: &mut String, op: &str, base: &str| {
        for g in 0..8 {
            let r: Vec<String> = (0..4).map(|k| format!("v{}.16b", 4 * g + k)).collect();
            s.push_str(&format!("\t{op} {{{}}}, [{base}], #64\n", r.join(", ")));
        }
    };
    for w in words {
        ld(&mut s, "ld1", "x19");
        s.push_str(&format!("\t.inst {w:#010x}\n"));
        ld(&mut s, "st1", "x20");
    }
    let n = words.len() * 512;
    s.push_str(&format!(
        "\tmov x0, #1\n\tadrp x1, outbuf\n\tadd x1, x1, :lo12:outbuf\n\tldr x2, ={n}\n\
         \tmov x8, #64\n\tsvc #0\n\tmov x0, #0\n\tmov x8, #93\n\tsvc #0\n\t.ltorg\n\
         \t.data\n\t.p2align 4\ninbuf:\n\t.incbin \"in.bin\"\n\t.bss\n\t.p2align 4\noutbuf:\n\t.zero {n}\n"
    ));
    let mut bin = Vec::with_capacity(n);
    for r in ins {
        for v in r {
            bin.extend_from_slice(&v.to_le_bytes());
        }
    }
    std::fs::write(tmp.join("in.bin"), &bin).unwrap();
    std::fs::write(tmp.join("mul.s"), s).unwrap();
    let ok = |c: &mut Command| c.output().is_ok_and(|o| o.status.success());
    assert!(ok(Command::new("clang")
        .args([
            "--target=aarch64-linux-gnu",
            "-march=armv8-a",
            "-c",
            "mul.s",
            "-o",
            "mul.o"
        ])
        .current_dir(tmp)));
    assert!(ok(Command::new("ld.lld")
        .args(["-static", "-o", "mul", "mul.o"])
        .current_dir(tmp)));
    let out = Command::new(qemu().expect("QEMU checked by setup"))
        .args(["-cpu", cpu, "./mul"])
        .current_dir(tmp)
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "qemu -cpu {cpu} failed: {:?}",
        out.status
    );
    assert_eq!(
        out.stdout.len(),
        n,
        "qemu wrote {} of {n} bytes",
        out.stdout.len()
    );
    out.stdout
        .chunks(512)
        .map(|c| {
            let mut r = [0u128; 32];
            for (k, v) in r.iter_mut().enumerate() {
                *v = u128::from_le_bytes(c[16 * k..16 * k + 16].try_into().unwrap());
            }
            r
        })
        .collect()
}

/// The Lean extension's result for one case (`cmd` is `extexec` or a mutant).
fn lean_run(d: &mut Driver, cmd: &str, w: u32, r: &Regs) -> Regs {
    d.send("new");
    for (k, v) in r.iter().enumerate() {
        d.send(&format!("vreg {k:x} {v:x}"));
    }
    let a = d.ask(&format!("{cmd} {w:x}"));
    assert_eq!(a, "ok", "{cmd} {w:08x}");
    let l = d.ask("vregs");
    let vs: Vec<u128> = l
        .split(' ')
        .skip(1)
        .map(|t| u128::from_str_radix(t, 16).unwrap())
        .collect();
    vs.try_into().unwrap()
}

/// Variants, their words, random cases, and QEMU's results on both CPUs.
struct Cases {
    vars: Vec<Variant>,
    words: Vec<u32>,
    ins: Vec<Regs>,
    outs: Vec<Regs>,
}

fn cases(tmp: &Path, seed: u64, per_form: usize, reps: usize) -> Cases {
    let mut rng = Rng(seed);
    let vs = variants(&mut rng, per_form);
    let enc = assemble(&vs.iter().map(|v| v.text.clone()).collect::<Vec<_>>());
    let mut vars = Vec::new();
    let mut words = Vec::new();
    for (v, e) in vs.iter().zip(&enc) {
        let w = e.unwrap_or_else(|| panic!("llvm-mc rejects '{}'", v.text));
        for _ in 0..reps {
            vars.push(v.clone());
            words.push(w);
        }
    }
    let ins: Vec<Regs> = words.iter().map(|_| random_regs(&mut rng)).collect();
    let outs = qemu_run(tmp, "max", &words, &ins);
    let a76 = qemu_run(tmp, "cortex-a76", &words, &ins);
    assert!(outs == a76, "QEMU -cpu max and -cpu cortex-a76 disagree");
    Cases {
        vars,
        words,
        ins,
        outs,
    }
}

fn mismatches(d: &mut Driver, cmd: &str, c: &Cases) -> Vec<String> {
    let mut bad = Vec::new();
    for k in 0..c.words.len() {
        let got = lean_run(d, cmd, c.words[k], &c.ins[k]);
        if got != c.outs[k] {
            let r = (0..32).find(|&j| got[j] != c.outs[k][j]).unwrap();
            bad.push(format!(
                "{} ({:08x}) case {k}: v{r} qemu {:032x} lean {:032x}",
                c.vars[k].text, c.words[k], c.outs[k][r], got[r]
            ));
        }
    }
    bad
}

#[test]
fn a64_mulelem_semantics_match_qemu() {
    let Some(bin) = setup() else {
        oracle::skipped("needs clang, ld.lld, llvm-mc, qemu-aarch64-static and a built lean/");
        return;
    };
    let tmp = tempfile::tempdir().unwrap();
    let c = cases(tmp.path(), 0x2545_f491_4f6c_dd1d, 8, 3);
    let mut d = Driver::start(&bin);
    let bad = mismatches(&mut d, "extexec", &c);
    d.quit();
    eprintln!(
        "a64 mulelem: {} cases ({} variants × 3 random states), {} disagree",
        c.words.len(),
        c.words.len() / 3,
        bad.len()
    );
    assert!(
        bad.is_empty(),
        "Lean and QEMU disagree:\n{}",
        bad[..bad.len().min(20)].join("\n")
    );
}

/// Mutants of the semantics (`a64exec extmut K`, defined in the driver, not in the trusted
/// layer) each disagree with QEMU somewhere: the comparison would see such a mistake.
#[test]
fn a64_mulelem_mutants_are_caught() {
    let Some(bin) = setup() else {
        oracle::skipped("see the module comment");
        return;
    };
    let tmp = tempfile::tempdir().unwrap();
    let c = cases(tmp.path(), 0x9e37_79b9_7f4a_7c15, 6, 1);
    let mut d = Driver::start(&bin);
    let mut missed = Vec::new();
    for (k, what) in [
        (1, "signedness of the long forms"),
        (2, "next element of Vm"),
        (3, "2 forms read the low half"),
        (4, "upper half of Vd kept"),
    ] {
        let bad = mismatches(&mut d, &format!("extmut {k}"), &c);
        eprintln!(
            "mutant {k} ({what}): {} of {} cases disagree",
            bad.len(),
            c.words.len()
        );
        if bad.is_empty() {
            missed.push(what);
        }
    }
    d.quit();
    assert!(missed.is_empty(), "mutants not caught: {missed:?}");
}

/// LLVM text of an instruction this family covers: an integer multiply by element of `.h`/`.s`
/// lanes (not the saturating doubling forms, floating point or dot product).
fn is_mulelem(t: &str) -> bool {
    let op = t.split(' ').next().unwrap_or("");
    let ops = [
        "mul", "mla", "mls", "smull", "umull", "smlal", "umlal", "smlsl", "umlsl",
    ];
    let base = op.strip_suffix('2').unwrap_or(op);
    ops.contains(&base)
        && (op == base || !["mul", "mla", "mls"].contains(&base))
        && t.ends_with(']')
}

#[test]
fn a64_mulelem_decoder_matches_llvm() {
    let Some(bin) = setup() else {
        oracle::skipped("see the module comment");
        return;
    };
    let mut rng = Rng(0x5eed_0fa6_4dec_0d0d);
    let vs = variants(&mut rng, 6);
    let texts: Vec<String> = vs.iter().map(|v| v.text.clone()).collect();
    let enc = assemble(&texts);
    let mut d = Driver::start(&bin);
    let mut bad = Vec::new();
    // every variant: the extension decodes llvm-mc's word to the variant's text
    let mut base: BTreeMap<u32, String> = BTreeMap::new();
    for (t, e) in texts.iter().zip(&enc) {
        let w = e.unwrap_or_else(|| panic!("llvm-mc rejects '{t}'"));
        let r = d.ask(&format!("extdecode {w:x}"));
        if r != format!("ext {t}") {
            bad.push(format!("{w:08x} '{t}': {r}"));
        }
        base.insert(w, t.clone());
    }
    // every single-bit flip of those words
    let flips: Vec<u32> = base
        .keys()
        .flat_map(|w| (0..32).map(move |b| w ^ (1 << b)))
        .filter(|v| !base.contains_key(v))
        .collect::<BTreeSet<_>>()
        .into_iter()
        .collect();
    let llvm = disassemble(&flips);
    let mut tally: BTreeMap<&str, usize> = BTreeMap::new();
    for (w, l) in flips.iter().zip(&llvm) {
        let r = d.ask(&format!("extdecode {w:x}"));
        let dot = l.as_deref().is_some_and(is_mulelem);
        let cat = match (dot, r.as_str()) {
            (true, r) if r == format!("ext {}", l.as_deref().unwrap()) => {
                "multiply by element, same text"
            }
            (true, _) => {
                bad.push(format!(
                    "{w:08x}: LLVM '{}', extension: {r}",
                    l.as_deref().unwrap()
                ));
                "multiply by element, different"
            }
            // (another extension family, dot product, may decode a flipped word)
            (false, r) if r.strip_prefix("ext ").is_some_and(is_mulelem) => {
                bad.push(format!(
                    "{w:08x}: LLVM '{}', but the extension decodes it: {r}",
                    l.as_deref().unwrap_or("undefined")
                ));
                "decoded as multiply by element, LLVM not"
            }
            (false, _) => match l {
                Some(_) => "another instruction",
                None => "undefined",
            },
        };
        *tally.entry(cat).or_default() += 1;
    }
    d.quit();
    eprintln!(
        "a64 mulelem decode: {} variants, {} distinct words, {} single-bit flips: {tally:?}",
        texts.len(),
        base.len(),
        flips.len()
    );
    assert!(bad.is_empty(), "decoder disagreements:\n{}", bad.join("\n"));
}
