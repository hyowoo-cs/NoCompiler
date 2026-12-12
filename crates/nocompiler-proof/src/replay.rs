//! `nocompiler proof replay`: check a certificate module (`safe prove --certs`, `OUT.lean.certs.lean`)
//! in separate Lean processes, for files too large for one.
//!
//! The certificate generator (`nocompiler_typed::certgen`) marks its output with
//! `-- nocompiler-certificate: record|part|final` lines. The record (everything before the first
//! marker, plus every `record` chunk) becomes `ProofRecord`; each `part` chunk becomes
//! `ProofPart<i>`, importing the record; the `final` chunks become `ProofReplay`, importing all of
//! them. Each module is compiled alone (`lake env lean -o M.olean --root=OUT`, `OUT` on the import
//! path), in that order, so no process holds more than one part's kernel checks.

use std::path::{Path, PathBuf};

use crate::lean_runtime::{self, Completion, Extra, Limits, Mode};

const MARKER: &str = "-- nocompiler-certificate: ";

/// The modules of a certificate file, in compilation order: `(name, source)`.
pub fn split(text: &str) -> Result<Vec<(String, String)>, String> {
    let mut head = String::new();
    let mut chunks: Vec<(&str, String)> = Vec::new();
    for line in text.split_inclusive('\n') {
        if let Some(kind) = line.strip_prefix(MARKER) {
            let kind = kind.trim_end();
            if !matches!(kind, "record" | "part" | "final") {
                return Err(format!("unknown certificate chunk `{kind}`"));
            }
            chunks.push((kind, String::new()));
        } else if let Some((_, body)) = chunks.last_mut() {
            body.push_str(line);
        } else {
            head.push_str(line);
        }
    }
    if chunks.is_empty() {
        return Err("no certificate chunks; regenerate the file with `safe prove --certs`".into());
    }
    // Imports do not carry `open` directives into the importing file.
    let opens: String = head
        .lines()
        .filter(|line| line.starts_with("open "))
        .map(|line| format!("{line}\n"))
        .collect();
    let mut record = head.clone();
    let (mut parts, mut finals) = (Vec::new(), String::new());
    for (kind, body) in chunks {
        match kind {
            "record" => record.push_str(&body),
            "part" => parts.push(body),
            _ => finals.push_str(&body),
        }
    }
    if parts.is_empty() || finals.is_empty() {
        return Err("incomplete certificate chunks (no part or no final)".into());
    }
    let mut modules = vec![("ProofRecord".to_owned(), record)];
    for (i, part) in parts.into_iter().enumerate() {
        modules.push((
            format!("ProofPart{i}"),
            format!("import ProofRecord\n{opens}{part}"),
        ));
    }
    let imports: String = modules
        .iter()
        .map(|(name, _)| format!("import {name}\n"))
        .collect();
    modules.push((
        "ProofReplay".to_owned(),
        format!("{imports}{opens}{finals}"),
    ));
    Ok(modules)
}

/// One replay run.
pub struct ReplayRequest {
    /// The certificate module.
    pub certificate: PathBuf,
    /// A new directory for the modules and their `.olean` files.
    pub output: PathBuf,
    /// The Lean project (its built library is on the import path).
    pub lean_dir: PathBuf,
    /// Write the modules without running Lean.
    pub emit_only: bool,
    /// Memory cap per Lean process (default 8G).
    pub memory: Option<String>,
    /// Wall-clock limit per Lean process in seconds (default 3600).
    pub timeout_secs: Option<u64>,
}

/// The outcome for one module.
pub struct ModuleRun {
    /// `ProofRecord`, `ProofPart<i>` or `ProofReplay`.
    pub name: String,
    /// Compiled to an `.olean` (false when not run).
    pub ok: bool,
    /// Wall-clock seconds.
    pub secs: f64,
    /// The first error line, if it failed.
    pub error: Option<String>,
}

/// Write the modules into `output` (which must not exist) and, unless `emit_only`, compile them
/// one by one, stopping at the first failure.
pub fn replay(req: &ReplayRequest) -> Result<Vec<ModuleRun>, String> {
    let text = std::fs::read_to_string(&req.certificate)
        .map_err(|e| format!("{}: {e}", req.certificate.display()))?;
    let modules = split(&text).map_err(|e| format!("{}: {e}", req.certificate.display()))?;
    std::fs::create_dir(&req.output).map_err(|e| format!("{}: {e}", req.output.display()))?;
    let output = std::path::absolute(&req.output).map_err(|e| e.to_string())?;
    for (name, source) in &modules {
        let path = output.join(format!("{name}.lean"));
        std::fs::write(&path, source).map_err(|e| format!("{}: {e}", path.display()))?;
    }
    let mut runs = Vec::new();
    for (name, _) in &modules {
        if req.emit_only {
            runs.push(ModuleRun {
                name: name.clone(),
                ok: false,
                secs: 0.0,
                error: None,
            });
            continue;
        }
        let run = compile(req, &output, name);
        let failed = run.error.is_some();
        runs.push(run);
        if failed {
            break;
        }
    }
    Ok(runs)
}

fn compile(req: &ReplayRequest, output: &Path, name: &str) -> ModuleRun {
    let source = output.join(format!("{name}.lean"));
    let olean = output.join(format!("{name}.olean"));
    let run = lean_runtime::run_with(
        &req.lean_dir,
        &source,
        Mode::Env,
        Limits {
            wall_secs: req.timeout_secs.or(Some(3600)),
            memory: Some(req.memory.as_deref().unwrap_or("8G")),
            ..Limits::default()
        },
        &Extra {
            lean_args: vec![
                "-o".into(),
                olean.clone().into_os_string(),
                format!("--root={}", output.display()).into(),
            ],
            lean_path: Some(output.to_path_buf()),
        },
    );
    let error = if run.success() && olean.is_file() {
        None
    } else if run.completion == Completion::Timeout {
        Some("timed out".to_owned())
    } else if run.completion == Completion::MemoryLimit {
        Some("memory limit".to_owned())
    } else {
        Some(run.diagnostic().to_owned())
    };
    ModuleRun {
        name: name.to_owned(),
        ok: error.is_none(),
        secs: run.secs,
        error,
    }
}

#[cfg(test)]
mod tests {
    use super::split;

    #[test]
    fn splits_record_parts_final() {
        let text = "import A\nopen NoCompiler X\ndef code := 1\n\
                    -- nocompiler-certificate: record\ndef certs := 2\n\
                    -- nocompiler-certificate: part\ntheorem p0 : True := trivial\n\
                    -- nocompiler-certificate: part\ntheorem p1 : True := trivial\n\
                    -- nocompiler-certificate: final\ntheorem all : True := trivial\n";
        let m = split(text).unwrap();
        let names: Vec<_> = m.iter().map(|(n, _)| n.as_str()).collect();
        assert_eq!(
            names,
            ["ProofRecord", "ProofPart0", "ProofPart1", "ProofReplay"]
        );
        assert_eq!(
            m[0].1,
            "import A\nopen NoCompiler X\ndef code := 1\ndef certs := 2\n"
        );
        assert_eq!(
            m[1].1,
            "import ProofRecord\nopen NoCompiler X\ntheorem p0 : True := trivial\n"
        );
        assert_eq!(
            m[3].1,
            "import ProofRecord\nimport ProofPart0\nimport ProofPart1\nopen NoCompiler X\n\
             theorem all : True := trivial\n"
        );
    }

    #[test]
    fn rejects_unmarked_and_incomplete() {
        assert!(split("def x := 1\n").is_err());
        assert!(split("-- nocompiler-certificate: record\ndef x := 1\n").is_err());
    }
}
