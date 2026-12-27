//! Additive CLI guidance. Never used to determine acceptance or exit codes.
use serde_json::{Value, json};
use std::path::Path;

macro_rules! link {
    ($path:literal) => {
        concat!(
            "https://github.com/nocompiler-dev/NoCompiler/blob/main/",
            $path
        )
    };
}
pub const CLI: &str = link!("docs/reference/cli.md");
pub const TRUST: &str = link!("docs/trust.md");
pub const HAND: &str = link!("docs/guides/handwritten-proofs.md");
pub const SYNTAX: &str = link!("docs/reference/syntax.md");
pub const CERT: &str =
    link!("docs/implementation/relational-checker.md#9-hand-supplied-lemmas-and-goals");
pub const RESIDUAL: &str = link!("docs/guides/lean-library.md#5-residual-goals");
pub const TUTORIAL: &str = link!("tutorial/octomap.md");
pub const SUPPORT: &str = link!("docs/reference/support-matrix.md");

pub fn quote(s: &str) -> String {
    if !s.is_empty()
        && s.bytes()
            .all(|b| b.is_ascii_alphanumeric() || b"_-./:=,+".contains(&b))
    {
        s.into()
    } else {
        format!("'{}'", s.replace('\'', "'\"'\"'"))
    }
}

pub fn lean_environment(project: &Path) -> Value {
    let project = project
        .canonicalize()
        .unwrap_or_else(|_| project.to_owned());
    json!({"project":project,"toolchain":std::fs::read_to_string(project.join("lean-toolchain")).ok().map(|s|s.trim().to_string())})
}

/// Existing status, verdict and proof fields remain authoritative.
pub fn attach(r: &mut Value) {
    let status = r["status"]
        .as_str()
        .or_else(|| r["result"].as_str())
        .unwrap_or("unknown");
    let verdict = r["verdict"].as_str().unwrap_or_default();
    let reason = r["proof_failure"]["reason"]
        .as_str()
        .or_else(|| r["reason"].as_str())
        .unwrap_or_default();
    let error = r["error"].as_str().unwrap_or_default().to_lowercase();
    let proved = matches!(
        status,
        "proved" | "function-proved" | "region-proved" | "typed-code-proved" | "proved-boundary"
    ) || status == "unchanged" && r["theorem"].is_string();
    let remaining = r["open_goals"]
        .as_array()
        .or_else(|| r["remaining_obligations"].as_array())
        .map(Vec::len);
    let (why, action, guide) = if proved {
        ("proved", "", TRUST)
    } else if status == "refuted" || verdict == "refuted" || reason == "not-equivalent" {
        (
            "refuted",
            "Review the confirmed counterexample and the candidate with analyze diff.",
            CLI,
        )
    } else if verdict == "timeout" || reason == "timeout" || error.starts_with("error: timed out") {
        (
            "timeout",
            "Inspect the last stage, elapsed time, partial segments and Lean log before retrying.",
            CLI,
        )
    } else if status == "resource-limit" || reason == "memory-limit" {
        (
            "resource-limit",
            "Inspect stage timings and memory use before retrying.",
            CLI,
        )
    } else if reason == "missing-axiom-audit" {
        (
            reason,
            "The theorem replay produced no axiom audit. Check the Stage 2 log and run proof inspect FILE --theorem NAME to inspect its axioms.",
            TRUST,
        )
    } else if reason == "theorem-not-established" {
        (
            reason,
            "Check the requested theorem and allowed axioms with proof inspect FILE --theorem NAME. Replay with proof check against the original statement.",
            TRUST,
        )
    } else if reason == "spawn-failure" {
        (
            reason,
            "Lean could not start. Check the project directory, executable permissions, PATH and lake env lean --version.",
            CLI,
        )
    } else if status == "unsupported"
        || r["checker_outcome"] == "unsupported"
        || verdict == "unsupported"
        || error.contains("unsupported")
    {
        (
            "unsupported",
            "Check ISA support and inspect the instruction with analyze disasm.",
            SUPPORT,
        )
    } else if verdict == "cert-error" || error.contains("certificate") && status == "invalid-input"
    {
        (
            "certificate",
            "Check cut points with equiv cert explain FILE --target ISA or regenerate with equiv cert infer.",
            CERT,
        )
    } else if verdict == "lean-error"
        || matches!(reason, "lean-error" | "audit-failed" | "build-failed")
        || error.contains("hand goal audit")
    {
        (
            "lean-error",
            "Inspect Lean errors and imports. Use proof inspect FILE --theorem NAME, then proof check with the original statement.",
            HAND,
        )
    } else if status == "checker-rejected"
        || error.contains("typed safety checker")
        || error.contains("required typed export")
    {
        (
            "memory-safety",
            "Inspect the failing rule and annotations. Export definitions for a handwritten proof where supported.",
            SYNTAX,
        )
    } else if r["dagn"] == "accepted" && r["lemma_slots"].is_string() {
        (
            "unresolved-obligations",
            "Complete each Lean rewrite lemma, place the file beside the original lemma file and register its theorem as shown in the template.",
            HAND,
        )
    } else if r["lemma_slots"].is_string() && remaining.is_some_and(|n| n > 0) {
        (
            "unresolved-obligations",
            "Inspect the path and assumptions. Replace every sorry using NoCompiler's Lean semantics. Inside each (goal ...) add (proof lean goals.slots.lean THEOREM) after (lits ...). Rerun with the same proof conditions.",
            HAND,
        )
    } else if status == "checker-accepted" {
        (
            "checker-accepted",
            "Only the checker accepted. Run prove with the same conditions for a Lean theorem.",
            TRUST,
        )
    } else if error.contains("invariant")
        || r["first_failure"]["what"]
            .as_str()
            .is_some_and(|s| s.contains("invariant"))
    {
        (
            "loop-invariant",
            "Check the loop invariant on entry and every back edge with analyze cfg.",
            CERT,
        )
    } else if status == "invalid-input"
        || reason == "invalid-input"
        || error.contains("symbol")
        || error.contains("function not found")
        || error.contains(": not in ")
        || error == "no .text"
    {
        (
            "invalid-input",
            "Check input files and selectors. List ELF symbols with analyze funcs FILE.",
            CLI,
        )
    } else if matches!(
        status,
        "exported"
            | "inspected"
            | "replayed"
            | "checked"
            | "generated"
            | "emitted"
            | "sides"
            | "typed-code-bound"
    ) {
        (status, "", HAND)
    } else {
        (
            "unknown",
            "Inspect the checker output. For a supported replacement, proof export generates the Lean obligation.",
            CLI,
        )
    };
    let mut actions = vec![];
    if !action.is_empty() {
        actions.push(json!({"action":if why=="unresolved-obligations" {"complete-lean-proof"}else{"inspect"},"message":action}));
    }
    let mut artifacts = r["artifacts"].as_object().cloned().unwrap_or_default();
    for (key, role) in [
        ("dir", "workspace"),
        ("module", "lean"),
        ("goals_file", "goals"),
        ("lemma_slots", "lean_template"),
        ("cert_text", "certificate"),
        ("lean_log", "log"),
    ] {
        if r[key].is_string() {
            artifacts.insert(role.into(), r[key].clone());
        }
    }
    r["diagnostic"] = json!({"status":status,"reason":why,"proof_established":proved,
        "remaining_obligations":remaining,"artifacts":artifacts,"next_actions":actions,"documentation":guide});
}

pub fn display(r: &Value) {
    let d = &r["diagnostic"];
    fn field(v: &Value) -> &str {
        v.as_str().unwrap_or_default()
    }
    let theorem = r["theorem"]
        .as_str()
        .or_else(|| r["proof"]["theorem"].as_str());
    let mut summary = vec![field(&d["status"])];
    if d["reason"] != d["status"] {
        summary.push(field(&d["reason"]));
    }
    summary.extend(
        [
            r["scope"].as_str(),
            r["property"].as_str(),
            r["proof"].as_str(),
            theorem,
        ]
        .into_iter()
        .flatten(),
    );
    eprintln!("{}", summary.join(" · "));
    if d["proof_established"] == true {
        if let (Some(left), Some(right)) = (r["left"].as_str(), r["right"].as_str()) {
            eprintln!("  {left} / {right}");
        }
        if r["requested_conditions"].is_object() {
            eprintln!("  Requested conditions: {}", r["requested_conditions"]);
        }
    } else if d["reason"] == "unresolved-obligations" {
        eprintln!(
            "Proof not established. The checker still needs Lean proofs for the open obligations."
        );
    }
    if let Some(error) = r["error"].as_str() {
        eprintln!("{error}");
    }
    if let Some(failures) = d["level1_failures"].as_array() {
        for failure in failures {
            eprintln!(
                "  {} (level 1): {}",
                field(&failure["function"]),
                field(&failure["reason"])
            );
            if let Some(goals) = failure["open_goals"].as_array() {
                for goal in goals {
                    eprintln!("    {}", field(goal));
                }
            }
            if r["functions"].is_array() {
                for role in ["goals", "lean_template", "log"] {
                    if let Some(path) = failure["artifacts"][role].as_str() {
                        eprintln!("    {role}: {path}");
                    }
                }
            }
        }
    }
    if let Some(a) = d["artifacts"].as_object() {
        for (role, path) in a {
            if let Some(p) = path.as_str().or_else(|| path["path"].as_str()) {
                eprintln!("  {role}: {p}");
            }
        }
    }
    if let Some(env) = d["lean"]["project"].as_str() {
        eprintln!("Lean project: {env} ({})", field(&d["lean"]["toolchain"]));
    }
    if let Some(n) = d["remaining_obligations"].as_u64() {
        eprintln!("Remaining obligations: {n}");
    }
    if let Some(actions) = d["next_actions"].as_array() {
        for action in actions {
            eprintln!("{}", field(&action["message"]));
        }
    }
    eprintln!("{}", field(&d["documentation"]));
}

#[test]
fn rejection_does_not_imply_refutation_or_a_proof() {
    for (mut r, why) in [
        (json!({"status":"unknown","verdict":"reject"}), "unknown"),
        (json!({"status":"checker-accepted"}), "checker-accepted"),
        (json!({"status":"refuted"}), "refuted"),
        (
            json!({"status":"resource-limit","proof_failure":{"reason":"timeout"}}),
            "timeout",
        ),
        (
            json!({"status":"invalid-input","verdict":"cert-error"}),
            "certificate",
        ),
        (
            json!({"status":"tool-error","checker_outcome":"unsupported"}),
            "unsupported",
        ),
    ] {
        attach(&mut r);
        assert_eq!(r["diagnostic"]["reason"], why);
        assert_eq!(r["diagnostic"]["proof_established"], false);
    }
}

#[test]
fn theorem_failures_take_priority_over_unused_goals() {
    for (reason, hint) in [
        ("missing-axiom-audit", "proof inspect"),
        ("theorem-not-established", "proof check"),
        ("spawn-failure", "lake env lean"),
    ] {
        let mut report = json!({"status":"not-established", "proof_failure":{"stage":"theorem","reason":reason},
            "lemma_slots":"unused", "open_goals":["slow"]});
        attach(&mut report);
        let d = &report["diagnostic"];
        assert_eq!(d["reason"], reason);
        assert_eq!(d["proof_established"], false);
        assert!(
            d["next_actions"][0]["message"]
                .as_str()
                .unwrap()
                .contains(hint)
        );
    }
}
