//! ARMv7E-M / Thumb-2 pairs for `nocompiler equiv prove` / `nocompiler-rel prove`:
//! the same Stage 1 / Stage 2 pipeline as AArch64 (`isa::aarch64`), backed by the Lean Thumb-2
//! relational checker (`NoCompiler.ISA.Armv7EM.Rel`) and certificate inference
//! (`NoCompiler.ISA.Armv7EM.Rel.Infer`).
//!
//! * The target comes from the linked ELF32 (`e_machine = 40`, `EM_ARM`) of both sides,
//!   `--target thumb`, or assembly detection.
//! * Stage 1 (compiled Lean): the certificate (given with `--cert`, or proposed by
//!   `ISA.Armv7EM.Rel.infer`), its check, and rejection explanations (`ISA.Armv7EM.Rel.explain`).
//! * Stage 2: the theorem `ISA.Armv7EM.Rel.PartialEquiv prof codeL DL eL codeR DR eR
//!   (ISA.Armv7EM.Rel.Pre prof cert) (ISA.Armv7EM.Rel.obsOf cert)`, by the library tactics
//!   (`NoCompiler.Tactic`: `nocompiler_table`, one kernel check per entry of the refutation table,
//!   and `nocompiler_kernel`), each part in the kernel (`--kernel`) or by `native_decide`
//!   (`set_option nocompiler.native true`).
//!
//! Nothing here is trusted: the verdict is a Lean theorem whose axioms are checked.

pub mod inference;
pub(crate) mod search;

use nocompiler_proof::axioms::Evidence;
use serde_json::{Map, Value, json};
use std::path::Path;

use crate::equivalence::{Opts, Side};

/// `EM_ARM`.
pub const EM_ARM: u16 = 40;

/// Is this linked side a Thumb-2 (`EM_ARM` ELF32) image?
pub fn is_thumb(s: &Side) -> bool {
    crate::isa::aarch64::machine(s) == Some(EM_ARM)
}

/// The result registers: `--outs` in AAPCS32 names (`r0,r1`, `sp`, `lr`, `ip`, `fp`);
/// RISC-V's default `a0` is `r0`.
pub fn outs(o: &Opts) -> Result<Vec<u8>, String> {
    let text = o.outs.as_deref().unwrap_or("r0");
    text.split(',')
        .filter(|x| !x.trim().is_empty())
        .map(|x| {
            let trimmed = x.trim();
            nocompiler_typed::target::Target::Thumb
                .parse_reg(trimmed)
                .map(|r| r.0)
                .ok_or_else(|| format!("--outs: unknown Thumb register {trimmed}"))
        })
        .collect()
}

/// Conservative stack frame bytes from Thumb `push` / `sub sp, #imm` instructions, rounded up to
/// 8 (AAPCS32 public stack alignment).
pub fn frame_bytes(s: &Side) -> u64 {
    let lo = ((s.entry.saturating_sub(s.base)) / 2) as usize;
    let hi = (lo + (s.size / 2) as usize).min(s.halfwords.len());
    let mut n = 0u64;
    let mut i = lo.min(hi);
    while i < hi {
        let hw = s.halfwords[i];
        if hw >= 0xE800 {
            if i + 1 < hi {
                let hw2 = s.halfwords[i + 1];
                // STMDB sp!, {reglist} (0xE92D <reglist>)
                if hw == 0xE92D {
                    n += 4 * u64::from(hw2.count_ones());
                }
            }
            i += 2;
        } else {
            // SUB (SP minus immediate) T1: 1011 0000 1 imm7 (0xB080..=0xB0FF)
            if (hw & 0xFF80) == 0xB080 {
                n += 4 * u64::from(hw & 0x7F);
            } else if (hw & 0xFE00) == 0xB400 {
                // PUSH {reglist[, lr]} T1: 1011 010 M reglist[7:0]
                n += 4 * u64::from((hw & 0x01FF).count_ones());
            }
            i += 1;
        }
    }
    n.div_ceil(8) * 8
}

fn profile_expr(l: &Side, r: &Side) -> &'static str {
    if l.thumb_dsp || r.thumb_dsp {
        "ISA.Armv7EM.Profile.withDsp"
    } else {
        "ISA.Armv7EM.Profile.base"
    }
}

fn code_def(name: &str, s: &Side) -> String {
    let hws: Vec<String> = s
        .halfwords
        .iter()
        .map(|h| format!("0x{h:04x}#16"))
        .collect();
    // the function and the functions it calls (run as part of it)
    let dom: Vec<String> = std::iter::once((s.entry, s.size))
        .chain(s.callees.iter().map(|c| (c.0, c.1)))
        .map(|(a, n)| format!("(0x{a:x}#32, {n})"))
        .collect();
    format!(
        "def code{name} : ISA.Armv7EM.Code := ⟨0x{:x}#32, #[{}]⟩\n\
         def D{name} : ISA.Armv7EM.Dom32 := [{}]\n\
         def e{name} : ISA.Armv7EM.Addr32 := 0x{:x}#32\n",
        s.base,
        hws.join(", "),
        dom.join(", "),
        s.entry
    )
}

fn header(l: &Side, r: &Side) -> String {
    format!(
        "import NoCompiler.ISA.Armv7EM.Rel.Infer\n\
         import NoCompiler.Rel.Checker.Gen.Observe\n\
         import NoCompiler.Tactic\n\
         set_option maxRecDepth 200000\n\
         set_option maxHeartbeats 0\n\
         namespace RelCheck\n\
         open NoCompiler NoCompiler.Rel\n\n\
         def prof : ISA.Armv7EM.Profile := {}\n\n\
         {}\n{}\n",
        profile_expr(l, r),
        code_def("L", l),
        code_def("R", r)
    )
}

/// Stage 2: prove `RelCheck.partial_equiv` by the library tactics, in the kernel (`--kernel`) or
/// by `native_decide`.
fn prove_cert(
    o: &Opts,
    l: &Side,
    r: &Side,
    cert: &str,
    tmp: &Path,
    res: &mut Map<String, Value>,
) -> Result<u8, String> {
    let mut thms = if o.kernel {
        String::new()
    } else {
        "set_option nocompiler.native true\n".to_string()
    };
    if o.kernel {
        let (main, ents) = crate::equivalence::split_table(cert)?;
        for (k, e) in ents.iter().enumerate() {
            thms += &format!("def ref_{k} : List (Tm × Bool) × List Logic.Cert := {e}\n");
        }
        thms += &format!("\ndef cert : Cert := {main}\n\n");
        thms += "theorem tab_ok : TableOk cert.table := by nocompiler_table\n\
             theorem rel_ok : ISA.Armv7EM.Rel.checkV prof codeL DL eL codeR DR eR cert = true := by nocompiler_kernel\n\
             theorem partial_equiv : ISA.Armv7EM.Rel.PartialEquiv prof codeL DL eL codeR DR eR (ISA.Armv7EM.Rel.Pre prof cert)\n    \
             (ISA.Armv7EM.Rel.obsOf cert) := ISA.Armv7EM.Rel.checkV_sound rel_ok tab_ok\n";
    } else {
        thms += &format!(
            "@[irreducible] def cert : Cert := {cert}\n\n\
             theorem rel_ok : ISA.Armv7EM.Rel.check prof codeL DL eL codeR DR eR cert = true := by nocompiler_kernel\n\
             theorem partial_equiv : ISA.Armv7EM.Rel.PartialEquiv prof codeL DL eL codeR DR eR (ISA.Armv7EM.Rel.Pre prof cert)\n    \
             (ISA.Armv7EM.Rel.obsOf cert) := ISA.Armv7EM.Rel.check_sound rel_ok\n"
        );
    }
    let module = format!("{}{thms}\nend RelCheck\n", header(l, r));
    let f2 = tmp.join("Stage2.lean");
    let evidence = Evidence {
        theorem: crate::equivalence::PARTIAL_EQUIV,
        policy: crate::equivalence::relational_policy(o.kernel),
    };
    std::fs::write(&f2, evidence.module(&module)).map_err(|e| e.to_string())?;
    let lr = crate::equivalence::run_lean(&f2, !o.kernel, None);
    res.insert("kernel_seconds".into(), json!(lr.secs));
    let errs = crate::equivalence::errors(&lr.out);
    let axs = evidence.report(&lr).filter(|a| !a.is_empty());
    res.insert(
        "mode".into(),
        json!(if o.kernel { "kernel" } else { "native" }),
    );
    let mut ax_list = axs.clone().unwrap_or_default();
    ax_list.sort();
    ax_list.dedup();
    res.insert("axioms".into(), json!(ax_list));
    let good = evidence.accepts(&lr, axs.as_deref()) && errs.is_empty();
    res.insert(
        "proof".into(),
        json!(if good { "partial" } else { "failed" }),
    );
    res.insert("module".into(), json!(f2.to_string_lossy()));
    if let Some(e) = errs.first() {
        res.insert("error".into(), json!(e));
    }
    Ok(if good {
        0
    } else {
        crate::equivalence::record_proof_failure(res, &lr, axs.as_deref())
    })
}

/// The Thumb-2 relational checker: returns exit code (0 accept/proved, 1 reject, 2 error).
pub fn general(
    o: &Opts,
    l: &Side,
    r: &Side,
    outs: &[u8],
    zone: u64,
    tmp: &Path,
    res: &mut Map<String, Value>,
) -> Result<u8, String> {
    let zone = if o.zone.is_some() || zone > 0 {
        zone
    } else {
        frame_bytes(l).max(frame_bytes(r))
    };
    res.insert("zone".into(), json!(zone));
    res.insert("typed".into(), json!(false));
    res.insert(
        "profile".into(),
        json!(if l.thumb_dsp || r.thumb_dsp {
            "armv7e-m+dsp"
        } else {
            "armv7-m"
        }),
    );

    let outs_lean = format!(
        "[{}]",
        outs.iter()
            .map(|x| x.to_string())
            .collect::<Vec<_>>()
            .join(", ")
    );
    let given_pre = o
        .pre
        .iter()
        .map(|p| crate::certificate::pre_term(p, crate::certificate::Target::Thumb))
        .collect::<Result<Vec<_>, _>>()?;
    let pre = format!("([{}] : List Tm)", given_pre.join(", "));
    let outs64: Vec<u64> = outs.iter().map(|&x| u64::from(x)).collect();
    let prepare = format!(
        "fun (X : Cert) => {{ X with outs := (X.outs ++ ({outs_lean} : List Reg)).eraseDups, pre := X.pre ++ {pre}{cut_pre} }}",
        // the given entry facts at every cut too (entry values are fixed; the checker
        // re-establishes them at each cut from the entry's)
        cut_pre = if given_pre.is_empty() {
            String::new()
        } else {
            format!(", cuts := X.cuts.map fun (C : Cut) => {{ C with facts := {pre} ++ C.facts }}")
        }
    );
    let make = if let Some(cf) = &o.cert {
        let text = std::fs::read_to_string(cf)
            .map_err(|e| format!("{cf}: {e}"))?
            .trim()
            .to_string();
        let gv = if text.starts_with('{') {
            text
        } else {
            match crate::certificate::parse_certificate_lean(
                crate::certificate::Target::Thumb,
                &text,
                Some(outs64),
                Some(zone),
                Some(&l.labels),
                Some(&r.labels),
            ) {
                Ok(c) => c,
                Err(e) => {
                    res.insert("verdict".into(), json!("cert-error"));
                    res.insert("error".into(), json!(e));
                    return Ok(2);
                }
            }
        };
        // a cut at an address that is not an instruction: never reached (fast `cert-error`)
        let bad = crate::search::misplaced_cuts(search::Thumb::new, l, r, &gv);
        if !bad.is_empty() {
            res.insert("verdict".into(), json!("cert-error"));
            res.insert("error".into(), json!(bad.join("; ")));
            return Ok(2);
        }
        format!(
            "let X0 : Cert := {gv}\n  let X0 := ({prepare}) X0\n  \
             {observe}\n  \
             let ok0 := {chk}\n  \
             let X := if ok0 && {k} then ISA.Armv7EM.Rel.withTable prof codeL DL eL codeR DR eR X0 else X0\n  \
             let ok := ok0",
            k = o.kernel,
            // native mode: one timed traversal (`Obs.checkStatsR`, `check`'s decider), its numbers
            // and its first failure printed (`REL stats`, `REL fail`)
            observe = if o.kernel {
                "let why0 : Option NoCompiler.Rel.Gen.Fail := none"
            } else {
                "let S ← NoCompiler.Rel.Gen.Obs.Stats.new\n  \
                 let t0 ← IO.monoNanosNow\n  \
                 let (segs, why0) ← NoCompiler.Rel.Gen.Obs.checkStatsR (ISA.Armv7EM.Rel.isa prof) (NoCompiler.Rel.Gen.Obs.statDec S (decArithWith (NoCompiler.Rel.Gen.Obs.statRef S (refutesT X0.table X0.search)))) S ISA.Armv7EM.Rel.keepRegs codeL DL (eL.zeroExtend 64) codeR DR (eR.zeroExtend 64) X0\n  \
                 NoCompiler.Rel.Gen.Obs.report S segs why0 ((← IO.monoNanosNow) - t0)"
            },
            chk = if o.kernel {
                "ISA.Armv7EM.Rel.check prof codeL DL eL codeR DR eR X0"
            } else {
                "why0.isNone"
            }
        )
    } else if let Some(cert) = if o.infer != "lean" {
        // the given facts as search terms (none given as Lean source)
        let pre: Option<Vec<crate::symbolic::term::P>> = o
            .pre
            .iter()
            .map(|p| {
                if p.trim_start().starts_with('(') {
                    return None;
                }
                crate::certificate::parse_expr(
                    p,
                    &std::collections::BTreeMap::new(),
                    crate::certificate::Target::Thumb,
                )
                .ok()
                .and_then(|t| crate::search::of_t(&t))
            })
            .collect();
        crate::search::ported_search(search::Thumb::new, o.kernel, l, r, outs, zone, &pre, res)
    } else {
        None
    } {
        // the ported Lean search found a certificate its own check accepts: Lean checks it once
        res.insert("inference".into(), json!("rust"));
        res.insert("candidates".into(), json!(1));
        format!(
            "let X0 : Cert := {cert}\n  let X0 := ({prepare}) X0\n  \
             let ok0 := ISA.Armv7EM.Rel.check prof codeL DL eL codeR DR eR X0\n  \
             let X := if ok0 && {k} then ISA.Armv7EM.Rel.withTable prof codeL DL eL codeR DR eR X0 else X0\n  \
             let ok := ok0",
            k = o.kernel
        )
    } else if o.infer != "lean" {
        // the Rust proposer (samples of the lifted code) by default; the Lean check decides (the
        // Lean proposer only with `--infer lean`)
        let start = std::time::Instant::now();
        let proposed = crate::isa::armv7em::inference::propose(l, r, outs, zone);
        res.insert(
            "propose_seconds".into(),
            json!(start.elapsed().as_secs_f64()),
        );
        match proposed {
            Err(reason) => {
                res.insert(
                    "inference_failure".into(),
                    json!({"code": reason.code, "message": reason.message}),
                );
                res.insert("inference".into(), json!("rust"));
                res.insert("candidates".into(), json!(0));
                res.insert("verdict".into(), json!("reject"));
                res.insert(
                    "why".into(),
                    json!([format!("no Rust certificate proposed: {}", reason.message)]),
                );
                return Ok(1);
            }
            Ok(candidates) => {
                res.insert("inference".into(), json!("rust"));
                let candidates = candidates
                    .iter()
                    .map(|text| {
                        crate::certificate::parse_certificate_lean(
                            crate::certificate::Target::Thumb,
                            text,
                            Some(outs64.clone()),
                            Some(zone),
                            Some(&l.labels),
                            Some(&r.labels),
                        )
                    })
                    .collect::<Result<Vec<_>, _>>()?;
                res.insert("candidates".into(), json!(candidates.len()));
                // (every candidate: their checks take seconds, the Lean search can take far longer)
                format!(
                    "let candidates : List Cert := [{}]
  let prepare : Cert → Cert := {prepare}
  let (XR, okR) := candidates.foldl (fun acc cand =>
    if acc.2 then acc else
    let Y := ISA.Armv7EM.Rel.houdini prof (prepare cand) codeL DL eL codeR DR eR 8
    (Y, ISA.Armv7EM.Rel.check prof codeL DL eL codeR DR eR Y))
    (prepare {{ outs := [], zone := {zone} }}, false)
  IO.println s!\"REL inference rust\"
  let (X, ok) := if okR then
      ((if {} then ISA.Armv7EM.Rel.withTable prof codeL DL eL codeR DR eR XR else XR), true)
    else (XR, false)",
                    candidates.join(", "),
                    o.kernel,
                )
            }
        }
    } else {
        res.insert("inference".into(), json!("lean"));
        format!(
            "let (X, ok) := ISA.Armv7EM.Rel.infer prof codeL DL eL codeR DR eR {outs_lean} {zone} {pre} {}",
            o.kernel
        )
    };
    let stage1 = format!(
        "{}\n\
         #eval show IO Unit from do\n  \
           let start ← IO.monoNanosNow\n  \
           {make}\n  \
           let elapsed := (← IO.monoNanosNow) - start\n  \
           IO.println s!\"REL search_ns {{elapsed}}\"\n  \
           IO.println s!\"REL verdict {{ok && {}}}\"\n  \
           IO.println s!\"REL cert {{X.toLean}}\"\n  \
           IO.println \"REL end\"\n  \
           if !ok && {explain} then\n    \
             for l in ISA.Armv7EM.Rel.explain prof codeL DL eL codeR DR eR X do IO.println s!\"REL why {{l}}\"\n\
         end RelCheck\n",
        header(l, r),
        if o.kernel {
            "ISA.Armv7EM.Rel.checkV prof codeL DL eL codeR DR eR X"
        } else {
            "true"
        },
        // the full re-exploration of the reasons: only without the first failure as data (a
        // given certificate in native mode prints it), or on request (`REL_EXPLAIN_FULL=1`)
        explain = o.kernel || o.cert.is_none() || std::env::var_os("REL_EXPLAIN_FULL").is_some(),
    );
    let f1 = tmp.join("Stage1.lean");
    std::fs::write(&f1, &stage1).map_err(|e| e.to_string())?;
    let lr = crate::equivalence::run_lean(&f1, true, None);
    res.insert("infer_seconds".into(), json!(lr.secs));
    if let Some(ns) =
        crate::equivalence::rel_line(&lr.out, "search_ns").and_then(|s| s.parse::<u64>().ok())
    {
        res.insert("lean_search_seconds".into(), json!(ns as f64 / 1e9));
    }
    let Some(verdict) = crate::equivalence::rel_line(&lr.out, "verdict") else {
        let err = crate::equivalence::lean_diagnostic(&lr.out);
        res.insert("verdict".into(), json!("lean-error"));
        res.insert("error".into(), json!(err));
        return Ok(2);
    };
    let ok = verdict.trim() == "true";
    if let Some(inf) = crate::equivalence::rel_line(&lr.out, "inference") {
        res.insert("inference".into(), json!(inf.trim()));
    }
    let cert = crate::equivalence::rel_cert(&lr.out).ok_or("no certificate printed")?;
    res.insert(
        "verdict".into(),
        json!(if ok { "accept" } else { "reject" }),
    );
    res.insert("nodes".into(), json!(cert.matches("pcL :=").count()));
    let mut why: Vec<String> = lr
        .out
        .lines()
        .filter_map(|x| x.strip_prefix("REL why "))
        .map(|w| crate::certificate::explain_text(nocompiler_typed::target::Target::Thumb, w))
        .collect();
    crate::equivalence::observe::stage1(
        &lr.out,
        res,
        &mut why,
        nocompiler_typed::target::Target::Thumb,
    );
    res.insert("why".into(), json!(why));
    let cert_lean = tmp.join("cert.lean");
    std::fs::write(&cert_lean, format!("{cert}\n")).map_err(|e| e.to_string())?;
    match crate::certificate::format_certificate(
        &cert,
        crate::certificate::Target::Thumb,
        Some(&l.labels),
        Some(&r.labels),
    ) {
        Ok(t) => {
            let p = tmp.join("cert.txt");
            std::fs::write(&p, &t).map_err(|e| e.to_string())?;
            res.insert("cert_text".into(), json!(p.to_string_lossy()));
        }
        Err(e) => {
            res.insert("cert_text_error".into(), json!(e));
        }
    }
    if !ok || !o.proves() {
        if ok {
            res.insert("cert".into(), json!(cert_lean.to_string_lossy()));
        }
        return Ok(if ok { 0 } else { 1 });
    }
    prove_cert(o, l, r, &cert, tmp, res)
}
