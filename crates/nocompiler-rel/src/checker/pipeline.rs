//! Shared relational path search. A backend renders its Lean program and supplies
//! its original search limits. Only audited Stage 2 evidence can establish a proof.
use super::general::{GOAL_IMPORTS, GoalItem, GoalProof, auto_goal, rel_cert, rel_line};
use crate::certificate::Target;
use crate::equivalence::{Opts, Side, errors, lean_diagnostic, run_lean_with_mem, write};
use crate::isa::rv64::rules;
use nocompiler_proof::lean_runtime::{self, Completion, Run};
use serde_json::{Map, Value, json};
use std::path::Path;

pub(crate) struct Runner<'a> {
    pub target: Target,
    pub o: &'a Opts,
    pub tmp: &'a Path,
    pub timeout: Option<u64>,
    pub slow_limit: Option<usize>,
    pub retry_slow: bool,
}

pub(crate) enum Search {
    Exit(u8),
    Checked {
        run: Run,
        ok: bool,
        head: String,
        hand: bool,
        cert: String,
    },
}

impl Runner<'_> {
    pub fn search(
        &self,
        mut goals: Vec<GoalItem>,
        header: impl Fn(&[GoalItem]) -> Result<String, String>,
        render: impl Fn(&str) -> String,
        sides: (&Side, &Side),
        res: &mut Map<String, Value>,
    ) -> Result<Search, String> {
        let Self {
            target,
            o,
            tmp,
            timeout,
            ..
        } = *self;
        let f1 = tmp.join("Stage1.lean");
        for round in 0.. {
            // The new slow queries below were not assumptions of this round.
            let used = goals.len();
            let head = header(&goals)?;
            write(&f1, &render(&head))?;
            let lr = run_lean_with_mem(&f1, !o.replacement, timeout, o.replacement);
            res.insert("infer_seconds".into(), json!(lr.secs));
            if record_stage1(
                target,
                o.lemmas.as_deref(),
                &mut goals,
                tmp,
                res,
                &lr,
                round,
            )? {
                return Ok(Search::Exit(5));
            }
            if o.replacement
                && let Some(status) = crate::equivalence::replacement_lean_failure(&lr)
            {
                res.insert("status".into(), json!(status));
                res.insert("error".into(), json!(lr.out.trim()));
                return Ok(Search::Exit(6));
            }
            let verdict = rel_line(&lr.out, "verdict")
                .filter(|_| !o.replacement || lr.success() && errors(&lr.out).is_empty());
            let Some(verdict) = verdict else {
                res.insert("verdict".into(), json!("lean-error"));
                res.insert("error".into(), json!(lean_diagnostic(&lr.out)));
                return Ok(Search::Exit(if o.replacement { 6 } else { 2 }));
            };
            let ok = verdict.trim() == "true";
            if let Some(ns) = rel_line(&lr.out, "search_ns").and_then(|s| s.parse::<u64>().ok()) {
                res.insert("lean_search_seconds".into(), json!(ns as f64 / 1e9));
            }
            if let Some(inf) = rel_line(&lr.out, "inference") {
                res.insert("inference".into(), json!(inf.trim()));
            }
            if used > 0 {
                let errs = errors(&lr.out);
                if !errs.is_empty() {
                    res.insert("verdict".into(), json!("lean-error"));
                    let detail = errs.join("; ").chars().take(2000).collect::<String>();
                    res.insert("error".into(), json!(format!(
                        "the goals' proofs (hg_NAME_ok : HandGoal hg_NAME := PROOF) do not check: {detail}"
                    )));
                    return Ok(Search::Exit(2));
                }
            }
            if self.extend(&mut goals, &lr.out, round, ok)? {
                continue;
            }
            report_goals(target, o.lemmas.as_deref(), &goals, tmp, res)?;
            let assumed = goals[..used].iter().any(|g| !g.proof.proved());
            let cert = rel_cert(&lr.out).ok_or("no certificate printed")?;
            res.insert(
                "verdict".into(),
                json!(if ok { "accept" } else { "reject" }),
            );
            self.certificate(&lr.out, &cert, sides, res)?;
            if ok && assumed && target != Target::Thumb {
                res.insert("verdict".into(), json!("accept (checker)"));
                res.insert("cert".into(), json!(tmp.join("cert.lean")));
                res.insert("note".into(), res["goal_note"].clone());
                return Ok(Search::Exit(0));
            }
            // Thumb historically requires every recorded query to be proved, even
            // if it was first reported as slow during the final round.
            if target == Target::Thumb && goals.iter().any(|g| !g.proof.proved()) {
                if ok {
                    res.insert("proof".into(), json!("open-goals"));
                    res.insert("cert".into(), json!(tmp.join("cert.lean")));
                    res.insert("verdict".into(), json!("accept-assuming-goals"));
                }
                return Ok(Search::Exit(1));
            }
            if ok && !o.proves() {
                res.insert("cert".into(), json!(tmp.join("cert.lean")));
            }
            return Ok(Search::Checked {
                run: lr,
                ok,
                head,
                hand: used > 0,
                cert,
            });
        }
        unreachable!()
    }

    fn extend(
        &self,
        goals: &mut Vec<GoalItem>,
        out: &str,
        round: u32,
        ok: bool,
    ) -> Result<bool, String> {
        let mut again = false;
        for (kind, lits, why) in queries(out, !ok, round) {
            if goals.iter().any(|g| g.lits == lits) {
                continue;
            }
            let name = format!("{kind}_{}", goals.len() + 1);
            let proof = match self.slow_limit {
                Some(limit) if kind == "slow" && goals.len() >= limit => {
                    GoalProof::Open(vec![format!(
                        "tactics not tried (past the first {limit} goals)"
                    )])
                }
                _ => auto_goal(&name, lits, self.o.kernel, self.tmp)?,
            };
            if kind == "goal" || self.retry_slow {
                again |= round < self.o.goal_rounds
                    || proof.proved() && round < self.o.goal_rounds.saturating_add(8);
            }
            goals.push(GoalItem {
                name,
                lits: lits.into(),
                found: Some(why),
                proof,
            });
        }
        Ok(!ok && again)
    }

    fn certificate(
        &self,
        out: &str,
        cert: &str,
        (l, r): (&Side, &Side),
        res: &mut Map<String, Value>,
    ) -> Result<(), String> {
        let target = self.target;
        if let Some(p) = rel_line(out, "paths") {
            let nums: Vec<u64> = p
                .trim_matches(|c| c == '(' || c == ')')
                .split(',')
                .filter_map(|x| x.trim().parse().ok())
                .collect();
            if let [max, total] = nums.as_slice() {
                res.insert("paths_max".into(), json!(max));
                res.insert("paths".into(), json!(total));
            }
        }
        res.insert("nodes".into(), json!(cert.matches("pcL :=").count()));
        let mut why: Vec<String> = out
            .lines()
            .filter_map(|x| x.strip_prefix("REL why "))
            .map(|w| crate::certificate::explain_text(target, w))
            .collect();
        crate::equivalence::observe::stage1(out, res, &mut why, target);
        res.insert("why".into(), json!(why));
        write(&self.tmp.join("cert.lean"), &format!("{cert}\n"))?;
        match crate::certificate::format_certificate(cert, target, Some(&l.labels), Some(&r.labels))
        {
            Ok(text) => {
                let p = self.tmp.join("cert.txt");
                write(&p, &text)?;
                res.insert("cert_text".into(), json!(p));
            }
            Err(e) => {
                res.insert("cert_text_error".into(), json!(e));
            }
        }
        Ok(())
    }
}

fn queries(
    out: &str,
    rejected: bool,
    round: u32,
) -> impl Iterator<Item = (&'static str, &str, String)> {
    let slow = out.lines().filter_map(|line| {
        let (secs, lits) = line.strip_prefix("REL slow ")?.split_once(' ')?;
        Some(("slow", lits, format!("undecided after {secs} s")))
    });
    let goal = rel_line(out, "goal").filter(|_| rejected).map(move |lits| {
        (
            "goal",
            lits,
            format!("the goal the rejection left open (round {})", round + 1),
        )
    });
    slow.chain(goal)
}

/// Report checked dependencies separately from obligations still assumed by search.
fn report_goals(
    target: Target,
    given: Option<&str>,
    goals: &[GoalItem],
    tmp: &Path,
    res: &mut Map<String, Value>,
) -> Result<(), String> {
    if goals.is_empty() {
        return Ok(());
    }
    let names = |pred: fn(&GoalItem) -> bool| {
        json!(
            goals
                .iter()
                .filter(|g| pred(g))
                .map(|g| &g.name)
                .collect::<Vec<_>>()
        )
    };
    res.insert("discovered_goals".into(), names(|g| g.found.is_some()));
    res.insert(
        "automatic_goals".into(),
        names(|g| matches!(g.proof, GoalProof::Auto(..))),
    );
    res.insert(
        "manual_goals".into(),
        names(|g| matches!(g.proof, GoalProof::Named(..))),
    );
    res.insert(
        "lemma_proofs".into(),
        Value::Object(
            goals
                .iter()
                .map(|g| (g.name.clone(), json!(g.proof.how())))
                .collect(),
        ),
    );
    let open: Vec<_> = goals
        .iter()
        .filter(|g| !g.proof.proved())
        .map(|g| {
            format!(
                "{}: {} ({})",
                g.name,
                crate::certificate::explain_text(target, &g.lits),
                g.found.as_deref().unwrap_or("from --lemmas")
            )
        })
        .collect();
    res.insert("open_goals".into(), json!(open));
    if open.is_empty() && goals.iter().all(|g| g.found.is_none()) {
        return Ok(());
    }
    // Never truncate a previous run's edits, even if --lemmas points into --keep.
    let dir = if tmp.join("goals.lem").symlink_metadata().is_ok()
        || tmp.join("goals.slots.lean").symlink_metadata().is_ok()
    {
        lean_runtime::workspace("goals-", Some(tmp))
            .map_err(|e| e.to_string())?
            .keep()
    } else {
        tmp.to_owned()
    };
    let lem = dir.join("goals.lem");
    let slots = dir.join("goals.slots.lean");
    res.insert("goals_file".into(), json!(lem));
    res.insert("lemma_slots".into(), json!(slots));
    if !open.is_empty() {
        res.insert("goal_note".into(),json!("Complete each open HandGoal, register (proof lean goals.slots.lean THEOREM) inside its goal, then rerun with --lemmas. Assumed goals do not establish a theorem."));
    }
    let mut text = match given {
        Some(f) => rules::relocated_lemmas(Path::new(f), &dir)?,
        None => String::new(),
    };
    for g in goals {
        if let Some(why) = &g.found {
            text += &format!(
                "; {why}; {}\n; {}\n(goal {}\n  (lits {}))\n\n",
                g.proof.how(),
                crate::certificate::explain_text(target, &g.lits).replace('\n', " "),
                g.name,
                g.lits
            );
        }
    }
    write(&lem, &text)?;
    let mut parts = vec![
        GOAL_IMPORTS.join("\n"),
        String::new(),
        "-- NoCompiler.Rel.Symbolic.HandGoal supplies HandGoal and goal_unfold.".into(),
        "-- The path literals (including the disputed condition) must be inconsistent.".into(),
        "-- After goal_unfold, inspect environment ρ and hypothesis h. Replace every sorry.".into(),
        "-- sorry is an unfinished placeholder and cannot establish a proof.".into(),
        "-- Check with lake env lean /absolute/path/to/goals.slots.lean in the Lean project."
            .into(),
        "-- Add each proof inside its (goal ...) in goals.lem, then rerun with --lemmas.".into(),
        "open NoCompiler NoCompiler.Rel".into(),
        String::new(),
    ];
    if let Some(context) = res.get("stage1_context").and_then(Value::as_str) {
        parts.push(format!("-- First reported failure: {context}"));
    }
    for g in goals {
        if let GoalProof::Open(why) = &g.proof {
            parts.push(format!(
                "-- {} ({})\n-- Path and assumptions: {}\n-- Automation: {}\n-- Register: (proof lean goals.slots.lean {})\ntheorem {} : HandGoal {} := by\n  goal_unfold\n  sorry\n",
                target.as_str(), g.found.as_deref().unwrap_or("from --lemmas"),
                crate::certificate::explain_text(target, &g.lits).replace('\n', " "),
                why.join("; ").replace('\n', " "), g.name,
                g.name,
                g.lits
            ));
        }
    }
    write(&slots, &parts.join("\n"))?;
    Ok(())
}

/// Record each round before any early return. A resource limit ends search immediately.
fn record_stage1(
    target: Target,
    given: Option<&str>,
    goals: &mut Vec<GoalItem>,
    tmp: &Path,
    res: &mut Map<String, Value>,
    lr: &Run,
    round: u32,
) -> Result<bool, String> {
    let log = tmp.join(format!("Stage1-{round}.log"));
    match write(&log, &lr.out) {
        Ok(()) => {
            res.insert("lean_log".into(), json!(log));
        }
        Err(e) => {
            res.insert("log_error".into(), json!(e));
        }
    }
    let context = rel_line(&lr.out, "why")
        .map(|why| crate::certificate::explain_text(target, why))
        .or_else(|| {
            rel_line(&lr.out, "fail")
                .and_then(|x| serde_json::from_str(x).ok())
                .map(|fail| crate::equivalence::observe::fail_text(&fail, target))
        });
    if let Some(context) = context {
        res.insert("stage1_context".into(), json!(context.replace('\n', " ")));
    }
    res.insert("goal_rounds".into(), json!(round));
    let limit = match lr.completion {
        Completion::Timeout => Some("timeout"),
        Completion::MemoryLimit => Some("memory-limit"),
        Completion::Stopped => Some("resource-limit"),
        _ => None,
    };
    if limit.is_none() && rel_line(&lr.out, "verdict").is_some() {
        return Ok(false);
    }
    res.insert("stopped_stage".into(), json!("stage1"));
    crate::equivalence::observe::stage1_partial(&lr.out, res);
    collect_partial(goals, &lr.out, round);
    report_goals(target, given, goals, tmp, res)?;
    if let Some(reason) = limit {
        res.insert("status".into(), json!("resource-limit"));
        res.insert("verdict".into(), json!(reason));
        res.insert(
            "error".into(),
            json!(format!("stage 1 stopped after {:.2} s ({reason})", lr.secs)),
        );
    }
    Ok(limit.is_some())
}

/// Preserve emitted obligations without starting more Lean processes after a limit.
fn collect_partial(goals: &mut Vec<GoalItem>, out: &str, round: u32) {
    for (kind, lits, why) in queries(out, true, round) {
        if !lits.trim_end().ends_with(']') || goals.iter().any(|g| g.lits == lits) {
            continue;
        }
        goals.push(GoalItem {
            name: format!("{kind}_{}", goals.len() + 1),
            lits: lits.into(),
            found: Some(why),
            proof: GoalProof::Open(vec!["not tried after interruption".into()]),
        });
    }
}

#[cfg(test)]
mod recovery_tests {
    use super::*;

    #[test]
    fn partial_goals_are_deduplicated_and_only_open_goals_get_slots() {
        let tmp = tempfile::tempdir().unwrap();
        let mut goals = vec![GoalItem {
            name: "auto".into(),
            lits: "[]".into(),
            proof: GoalProof::Auto("import A".into(), "omega".into()),
            found: Some("slow".into()),
        }];
        collect_partial(
            &mut goals,
            "REL slow 4 []\nREL slow 5 [(.var 10, false)]\nREL goal [(.var 10, false)]\nREL slow 6 [(",
            0,
        );
        assert_eq!(goals.len(), 2);
        let mut res = Map::new();
        for (target, reg) in [
            (Target::Riscv64, "a0"),
            (Target::Aarch64, "x10"),
            (Target::Thumb, "r10"),
        ] {
            report_goals(target, None, &goals, tmp.path(), &mut res).unwrap();
            assert_eq!(res["automatic_goals"], json!(["auto"]));
            assert_eq!(res["open_goals"].as_array().unwrap().len(), 1);
            let slots = std::fs::read_to_string(res["lemma_slots"].as_str().unwrap()).unwrap();
            assert!(slots.contains(reg), "{slots}");
            assert!(!slots.contains("theorem auto"));
        }
        assert!(
            std::fs::read_to_string(tmp.path().join("goals.slots.lean"))
                .unwrap()
                .contains("riscv64")
        );
    }
}

#[cfg(test)]
mod search_tests {
    use super::*;

    #[test]
    fn slow_limit_and_retry_policy_do_not_change_the_verdict() {
        let tmp = tempfile::tempdir().unwrap();
        let opts = Opts {
            goal_rounds: 1,
            ..Default::default()
        };
        let mut runner = Runner {
            target: Target::Aarch64,
            o: &opts,
            tmp: tmp.path(),
            timeout: None,
            slow_limit: Some(0),
            retry_slow: false,
        };
        let slow = "REL slow 1 [(.blit true, false)]";
        let mut goals = Vec::new();
        assert!(!runner.extend(&mut goals, slow, 0, false).unwrap());
        assert_eq!(goals.len(), 1);
        assert!(!goals[0].proof.proved());
        runner.retry_slow = true;
        assert!(!runner.extend(&mut goals, slow, 0, false).unwrap());
        assert!(runner.extend(&mut vec![], slow, 0, false).unwrap());
        assert!(!runner.extend(&mut vec![], slow, 1, false).unwrap());
        assert!(!runner.extend(&mut vec![], slow, 0, true).unwrap());
    }

    #[test]
    fn relocated_proofs_still_resolve_from_a_new_workspace() {
        let tmp = tempfile::tempdir().unwrap();
        let input = tmp.path().join("original proof");
        std::fs::create_dir(&input).unwrap();
        let file = input.join("goals.lem");
        std::fs::write(input.join("proof.lean"), "previous proof").unwrap();
        std::fs::write(&file, "(goal old (lits []) (proof lean\n proof.lean old))").unwrap();
        let generated = rules::relocated_lemmas(&file, tmp.path()).unwrap();
        let gs = rules::parse_goals(&generated, tmp.path()).unwrap();
        let (path, name) = gs[0].proof.as_ref().unwrap();
        assert_eq!(name, "old");
        assert_eq!(std::fs::read_to_string(path).unwrap(), "previous proof");
    }
}
