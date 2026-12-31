//! `STITCHWORT_DUMP_KERNEL`: the type and value the kernel is given for one
//! declaration (crates/elab/src/kernel.rs). `STITCHWORT_BIG_READBACK`: every
//! read-back over a node count, with a backtrace (crates/core/src/budget.rs).

use std::path::Path;
use std::process::Command;

use crate::library::{FRESH, Fresh as _};
use crate::temp_folder::TempFolder;

#[test]
fn dumps_the_named_declarations_type_and_value_once() {
    let dir = TempFolder::new("stitchwort-kernel-dump");
    let path = dir.join("dump.sw");
    std::fs::write(&path, "def double (n: Nat): Nat := n\n").expect("write source");

    let out = Command::new(env!("CARGO_BIN_EXE_stitchwort"))
        .args(["check", "--no-cache"])
        .arg(&path)
        .env("STITCHWORT_DUMP_KERNEL", "Main.double")
        .output()
        .expect("run stitchwort");
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(out.status.success(), "check failed:\n{stderr}");
    assert!(
        stderr
            .lines()
            .any(|line| line == "kernel dump: Main.double"),
        "{stderr}"
    );
    assert!(stderr.contains("  type: Nat → Nat"), "{stderr}");
    assert!(stderr.contains("  value: "), "{stderr}");
    assert_eq!(
        stderr.matches("kernel dump: ").count(),
        1,
        "printed once:\n{stderr}"
    );
}

#[test]
fn dumps_case_tree_arms_only_in_full_mode() {
    let dir = TempFolder::new("stitchwort-kernel-full");
    let path = dir.join("full.sw");
    std::fs::write(
        &path,
        "def parity (b: Bool): Nat := match b with\n  | True => 1\n  | False => 0\n",
    )
    .expect("write source");
    let run = |full: bool| {
        let mut command = Command::new(env!("CARGO_BIN_EXE_stitchwort"));
        command
            .args(["check", "--no-cache"])
            .arg(&path)
            .env("STITCHWORT_DUMP_KERNEL", "Main.parity");
        if full {
            command.env("STITCHWORT_DUMP_KERNEL_FULL", "1");
        } else {
            command.env_remove("STITCHWORT_DUMP_KERNEL_FULL");
        }
        let out = command.output().expect("run stitchwort");
        let stderr = String::from_utf8_lossy(&out.stderr).into_owned();
        assert!(out.status.success(), "check failed:\n{stderr}");
        stderr
    };

    let plain = run(false);
    assert!(plain.contains("kernel dump: Main.parity"), "{plain}");
    assert!(plain.contains("case b of …"), "{plain}");
    assert!(!plain.contains("True =>"), "{plain}");

    let full = run(true);
    assert!(full.contains("kernel dump: Main.parity"), "{full}");
    assert!(
        full.contains("case b of { False => 0 | True => 1 }"),
        "{full}"
    );
    assert!(!full.contains("case b of …"), "{full}");
}

#[test]
fn reports_readbacks_over_the_given_node_count() {
    let dir = TempFolder::new("stitchwort-big-readback");
    let path = dir.join("readback.sw");
    // Unfolding `big` reads its body back: four nodes a `replicate`, plus
    // the argument.
    let source = "import Std (List, Nat, Eq)\n\n\
         def replicate: Nat -> a -> List a\n  \
         | Zero, x => Nil\n  \
         | Succ n, x => Cons x (replicate n x)\n\n\
         opaque def big (n: Nat): List Nat := replicate 1 n\n\n\
         theorem t (n: Nat): big n = big n unfolding big := \
         rewrite (byComputing: big n = big n)\n";
    std::fs::write(&path, source).expect("write source");

    let out = Command::new(env!("CARGO_BIN_EXE_stitchwort"))
        .args(["check", "--no-cache"])
        .arg(&path)
        .env("STITCHWORT_BIG_READBACK", "1")
        .output()
        .expect("run stitchwort");
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(out.status.success(), "check failed:\n{stderr}");
    assert!(
        stderr
            .lines()
            .any(|line| line.starts_with("big readback: ") && line.contains("nodes in Main.t")),
        "no report for Main.t:\n{stderr}"
    );
    // The report names the source line of the proof step (SW-4630): the
    // `theorem` line, 9.
    assert!(
        stderr
            .lines()
            .any(|line| line.starts_with("  at:") && line.contains("readback.sw:9:")),
        "no source position:\n{stderr}"
    );

    let out = Command::new(env!("CARGO_BIN_EXE_stitchwort"))
        .args(["check", "--no-cache"])
        .arg(&path)
        .env_remove("STITCHWORT_BIG_READBACK")
        .output()
        .expect("run stitchwort");
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(out.status.success(), "check failed:\n{stderr}");
    assert!(
        !stderr
            .lines()
            .any(|line| line.starts_with("big readback: ")),
        "reported with the variable unset:\n{stderr}"
    );
}

/// The steps of each declaration in `check --timings`'s "steps by phase"
/// table: the name, then the total and the five phase columns.
fn phase_rows(stderr: &str) -> Vec<(String, Vec<u64>)> {
    let mut lines = stderr
        .lines()
        .skip_while(|l| !l.starts_with("steps by phase"));
    let header = lines.next().expect("the phase table's header");
    for column in ["steps", "walk", "unify", "apply", "read-back", "other"] {
        assert!(header.contains(column), "{column} in {header}");
    }
    lines
        .take_while(|l| !l.is_empty())
        .map(|l| {
            // A label may hold spaces (a component's declarations), so the
            // six counts are taken from the right.
            let words: Vec<&str> = l.split_whitespace().collect();
            let (name, counts) = words.split_at(words.len() - 6);
            (
                name.join(" "),
                counts.iter().map(|w| w.parse().expect("a count")).collect(),
            )
        })
        .collect()
}

#[test]
fn step_phases_add_up_to_each_declarations_steps() {
    let dir = TempFolder::new("stitchwort-step-phases");
    let path = dir.join("phases.sw");
    std::fs::write(
        &path,
        "import Std (List, Nat)\n\n\
         def twice (xs: List Nat): List Nat := List.append xs xs\n",
    )
    .expect("write source");
    let run = |phases: bool| {
        let mut command = Command::new(env!("CARGO_BIN_EXE_stitchwort"));
        command
            .args(["check", "--no-cache", "--timings=all"])
            .arg(&path);
        if phases {
            command.env("STITCHWORT_STEP_PHASES", "1");
        }
        let out = command.output().expect("run stitchwort");
        let stderr = String::from_utf8_lossy(&out.stderr).into_owned();
        assert!(out.status.success(), "check failed:\n{stderr}");
        stderr
    };

    let off = run(false);
    assert!(!off.contains("steps by phase"), "{off}");

    let on = run(true);
    let rows = phase_rows(&on);
    let twice = rows.iter().find(|(name, _)| name == "twice");
    assert!(twice.is_some(), "twice in\n{on}");
    for (name, columns) in &rows {
        assert_eq!(columns.len(), 6, "{name}: {columns:?}");
        assert_eq!(
            columns[1..].iter().sum::<u64>(),
            columns[0],
            "{name}'s phases sum to its steps"
        );
    }
    assert!(
        rows.iter().any(|(_, c)| c[1..5].iter().any(|&n| n > 0)),
        "some step is charged to a named phase:\n{on}"
    );
}

#[test]
fn no_project_cache_checks_the_project_afresh_without_touching_its_entry() {
    let base = TempFolder::new("stitchwort-project-cache");
    let src = base.join("src");
    std::fs::create_dir_all(&src).expect("create project");
    std::fs::write(base.join("stitchwort.yaml"), "").expect("write config");
    std::fs::write(
        src.join("a.sw"),
        "namespace A\n\ndef x: Nat := 1\n\ntest \"x\" := x == 1\n",
    )
    .expect("write source");
    let check = |extra: &[&str]| {
        let out = Command::new(env!("CARGO_BIN_EXE_stitchwort"))
            .args(["check", "--timings=all"])
            .args(extra)
            .current_dir(&base)
            .output()
            .expect("run stitchwort");
        let stderr = String::from_utf8_lossy(&out.stderr).into_owned();
        assert!(out.status.success(), "check failed:\n{stderr}");
        stderr
    };
    let cold = check(&[]);
    assert!(!cold.contains("A (cached)"), "{cold}");
    let warm = check(&[]);
    assert!(warm.contains("A (cached)"), "{warm}");

    let fresh = check(&["--no-project-cache"]);
    assert!(!fresh.contains("A (cached)"), "A checked afresh:\n{fresh}");
    // The project's entry is untouched: the next plain check still hits it.
    assert!(check(&[]).contains("A (cached)"));
}

/// `STITCHWORT_KERNEL_DEBUG` prints a kernel refusal as it happens, and
/// nothing for a check the kernel accepts (SW-4982). `E-TERMINATION` is the
/// kernel's own.
#[test]
fn prints_each_kernel_refusal_under_kernel_debug() {
    let dir = TempFolder::new("stitchwort-kernel-debug");
    let bad = dir.join("bad.sw");
    std::fs::write(&bad, "def forever: Nat := forever\n").expect("write source");
    let good = dir.join("good.sw");
    std::fs::write(&good, "def double (n: Nat): Nat := n\n").expect("write source");
    let run = |path: &std::path::Path, debug: Option<&str>| {
        let mut command = Command::new(env!("CARGO_BIN_EXE_stitchwort"));
        command.args(["check", "--no-cache"]).arg(path);
        if let Some(value) = debug {
            command.env("STITCHWORT_KERNEL_DEBUG", value);
        }
        let out = command.output().expect("run stitchwort");
        String::from_utf8_lossy(&out.stderr).into_owned()
    };

    let on = run(&bad, Some("1"));
    let line = on
        .lines()
        .find(|line| line.starts_with("kernel refused "))
        .unwrap_or_else(|| panic!("no kernel line:\n{on}"));
    assert!(line.contains("Main.forever"), "{line}");
    assert!(line.contains("E-TERMINATION"), "{line}");
    assert!(line.contains("file"), "{line}");

    // One refused as it is declared is named too, with its type: here the
    // equation of the catch-all arm, which can't be stated without what the
    // arm knows of `n` (SW-7363).
    let equation = dir.join("equation.sw");
    std::fs::write(
        &equation,
        "def apart (n: Nat) [auto ok: n ≠ 3]: Nat := n\n\n\
         def plain (n: Nat): Nat := match n with\n  | 3 => 0\n  | _ => apart n\n",
    )
    .expect("write source");
    let refused = run(&equation, Some("1"));
    let mut lines = (refused.lines()).skip_while(|line| !line.starts_with("kernel refused "));
    let line = lines.next().unwrap_or_default();
    assert!(
        line.contains("Main.plain.eq2: E-TYPE-MISMATCH"),
        "{refused}"
    );
    let ty = lines.next().unwrap_or_default();
    assert!(ty.starts_with("  its type: "), "{refused}");
    assert!(ty.contains("plain n = apart n"), "{refused}");

    assert!(!run(&bad, None).contains("kernel refused"));
    assert!(!run(&bad, Some("0")).contains("kernel refused"));
    assert!(!run(&good, Some("1")).contains("kernel refused"));
}

/// `STITCHWORT_TRACE_UNIFY` prints the unifier's comparisons and the
/// unknowns it solves, only while a declaration matching the filter is
/// checked, and nothing without it (SW-5462). `STITCHWORT_TRACE_ROWS`
/// prints the effect-row decisions the same way.
#[test]
fn traces_unification_and_rows_only_when_asked() {
    let dir = TempFolder::new("stitchwort-trace");
    let path = dir.join("trace.sw");
    std::fs::write(
        &path,
        "import Std (Function)\n\ndef idf [a: Type] (x: a): a := x\n\ndef traced: Nat := idf 3\n\n\
         def double (n: Nat): Nat := n + n\n\ndef succ (n: Nat): Nat := n + 1\n\n\
         def rowed: Nat := Function.compose double succ 3\n",
    )
    .expect("write source");
    let run = |var: &str, value: Option<&str>| {
        let mut command = Command::new(env!("CARGO_BIN_EXE_stitchwort"));
        command.args(["check", "--no-cache"]).arg(&path);
        if let Some(value) = value {
            command.env(var, value);
        }
        let out = command.output().expect("run stitchwort");
        let stderr = String::from_utf8_lossy(&out.stderr).into_owned();
        assert!(out.status.success(), "check failed:\n{stderr}");
        stderr
    };

    let on = run("STITCHWORT_TRACE_UNIFY", Some("traced"));
    assert!(on.contains("[unify] "), "{on}");
    assert!(on.contains("solved ?"), "no solved unknown:\n{on}");
    assert!(on.contains("≟"), "{on}");

    let other = run("STITCHWORT_TRACE_UNIFY", Some("NoSuchDeclaration"));
    assert!(!other.contains("[unify]"), "{other}");
    assert!(!run("STITCHWORT_TRACE_UNIFY", None).contains("[unify]"));
    assert!(!run("STITCHWORT_TRACE_UNIFY", Some("0")).contains("[unify]"));

    let rows = run("STITCHWORT_TRACE_ROWS", Some("rowed"));
    assert!(rows.contains("[rows] "), "{rows}");
    assert!(rows.contains("row settled"), "{rows}");
    assert!(rows.contains("open_rows"), "{rows}");
    assert!(!run("STITCHWORT_TRACE_ROWS", Some("traced")).contains("[rows]"));
    assert!(!run("STITCHWORT_TRACE_ROWS", None).contains("[rows]"));
}

/// `STITCHWORT_TRACE_MATCH` prints a proof `match`'s attempts (their
/// scrutinees, the proofs taken out, the motive and whether it is
/// well-formed), only while a declaration matching the filter is checked
/// (SW-7019).
#[test]
fn traces_a_proof_match_only_when_asked() {
    let dir = TempFolder::new("stitchwort-trace-match");
    let path = dir.join("trace.sw");
    std::fs::write(
        &path,
        "import Std (Eq, Fail, Nat, Result)\n\n\
         type Sq = { side: Nat, odd: side % 2 = 1 }\n\n\
         def mk (n k: Nat): {Fail} Sq :=\n\
         \x20 if k != 0 then Fail.fail \"no\"\n\
         \x20 else if n % 2 == 1 then { side = n }\n\
         \x20 else Fail.fail \"even\"\n\n\
         theorem mkSound ∀ (n k: Nat) (sq: Sq) (ok: Fail.toResult (() => mk n k) = Ok sq): \
         sq.side % 2 = 1 :=\n\
         \x20 match z: k != 0 with\n\
         \x20   | False =>\n\
         \x20     match odd: n % 2 == 1 with\n\
         \x20       | True => rewrite (Eq.cong Sq.side (Result.okInjective ok)).flipped then odd.read\n",
    )
    .expect("write source");
    let run = |value: Option<&str>| {
        let mut command = Command::new(env!("CARGO_BIN_EXE_stitchwort"));
        command.args(["check", "--no-cache"]).arg(&path);
        if let Some(value) = value {
            command.env("STITCHWORT_TRACE_MATCH", value);
        }
        let out = command.output().expect("run stitchwort");
        let stderr = String::from_utf8_lossy(&out.stderr).into_owned();
        assert!(out.status.success(), "check failed:\n{stderr}");
        stderr
    };

    let on = run(Some("mkSound"));
    assert!(on.contains("[match] attempt (first)"), "{on}");
    assert!(on.contains("motive: "), "{on}");
    assert!(on.contains("takes out proof"), "no proof taken out:\n{on}");
    assert!(on.contains("known by its place"), "{on}");
    assert!(on.contains("motive accepted"), "{on}");

    assert!(!run(Some("NoSuchDeclaration")).contains("[match]"));
    assert!(!run(None).contains("[match]"));
    assert!(!run(Some("0")).contains("[match]"));
}

/// `STITCHWORT_TRACE_MATCH` also prints the hidden-equation memos' key and
/// whether each look-up hit (SW-7033).
#[test]
fn traces_the_hidden_equation_memos() {
    let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../examples/accept/cases-match-auto-hidden-equation-at-leaf.sw");
    let run = |value: Option<&str>| {
        let mut command = Command::new(env!("CARGO_BIN_EXE_stitchwort"));
        command.args(["check", "--no-cache"]).arg(&path);
        if let Some(value) = value {
            command.env("STITCHWORT_TRACE_MATCH", value);
        }
        let out = command.output().expect("run stitchwort");
        let stderr = String::from_utf8_lossy(&out.stderr).into_owned();
        assert!(out.status.success(), "check failed:\n{stderr}");
        stderr
    };
    let on = run(Some("leafNeeds"));
    assert!(on.contains("memo key: "), "{on}");
    assert!(on.contains("WantedMemo: "), "{on}");
    assert!(on.contains("AutoMemo: miss"), "{on}");
    assert!(!run(None).contains("memo key"));
}

/// `STITCHWORT_TRACE_REWRITE` prints each search of a `rewrite` step (its
/// reading, what it carries, the motive and whether it was checked), only
/// while a declaration matching the filter is checked (SW-7023).
#[test]
fn traces_a_rewrite_only_when_asked() {
    let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../examples/accept/rewrite-under-decided-ne-if.sw");
    let run = |value: Option<&str>| {
        let mut command = Command::new(env!("CARGO_BIN_EXE_stitchwort"));
        command.args(["check", "--no-cache"]).arg(&path);
        if let Some(value) = value {
            command.env("STITCHWORT_TRACE_REWRITE", value);
        }
        let out = command.output().expect("run stitchwort");
        let stderr = String::from_utf8_lossy(&out.stderr).into_owned();
        assert!(out.status.success(), "check failed:\n{stderr}");
        stderr
    };

    let on = run(Some("mkOk"));
    assert!(on.contains("[rewrite] attempt (unfolded"), "{on}");
    assert!(on.contains("[rewrite]   rule: "), "{on}");
    assert!(on.contains("[rewrite]   motive: "), "{on}");
    assert!(on.contains("check_motive: checked, well-formed"), "{on}");
    assert!(on.contains("decision proofs carried"), "{on}");

    assert!(!run(Some("NoSuchDeclaration")).contains("[rewrite]"));
    assert!(!run(None).contains("[rewrite]"));
    assert!(!run(Some("0")).contains("[rewrite]"));
}

/// `STITCHWORT_TRACE_MISMATCH` prints both types of a mismatch in full, with
/// the moves between rows that the message leaves out, only while a declaration
/// matching the filter is checked (SW-8781).
#[test]
fn traces_both_sides_of_a_mismatch_only_when_asked() {
    let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../examples/reject/law-moved-through-two-rows.sw");
    let run = |value: Option<&str>| {
        let mut command = Command::new(env!("CARGO_BIN_EXE_stitchwort"));
        command.arg("check").arg(&path);
        if let Some(value) = value {
            command.env("STITCHWORT_TRACE_MISMATCH", value);
        }
        let out = command.output().expect("run stitchwort");
        String::from_utf8_lossy(&out.stderr).into_owned()
    };
    let on = run(Some("moved"));
    let line = |side: &str| {
        let start = format!("[mismatch] {side}: ");
        (on.lines().find(|l| l.starts_with(&start))).unwrap_or_else(|| panic!("no {side}: {on}"))
    };
    let moves = |side: &str| line(side).matches("Effect.translate").count();
    assert!(moves("found") > moves("expected"), "{on}");
    assert!(!run(Some("NoSuchDeclaration")).contains("[mismatch]"));
    assert!(!run(None).contains("[mismatch]"));
}

/// `STITCHWORT_TRACE_CASES` prints each case of a `cases` with its steps,
/// which its phases add up to, only while a declaration matching the filter
/// is checked (SW-8091).
#[test]
fn traces_the_steps_of_each_case_only_when_asked() {
    let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../examples/accept/cases-bool.sw");
    let run = |value: Option<&str>| {
        let mut command = Command::new(env!("CARGO_BIN_EXE_stitchwort"));
        command.args(["check", "--no-cache"]).arg(&path);
        if let Some(value) = value {
            command.env("STITCHWORT_TRACE_CASES", value);
        }
        let out = command.output().expect("run stitchwort");
        let stderr = String::from_utf8_lossy(&out.stderr).into_owned();
        assert!(out.status.success(), "check failed:\n{stderr}");
        stderr
    };
    let steps = |text: &str| -> u64 {
        let digits: String = text.chars().filter(char::is_ascii_digit).collect();
        digits.parse().expect("a count")
    };

    // `(a ∨ b) = (b ∨ a)`: two splits, three closed cases.
    let on = run(Some("orComm"));
    assert!(on.contains("[cases] attempt ("), "{on}");
    assert!(on.contains("[cases] case 1 (before any split): "), "{on}");
    assert!(on.contains("; split on a"), "{on}");
    assert!(on.contains("; closed (by computation)"), "{on}");
    assert!(on.contains(" nodes, with the hypotheses "), "{on}");
    let (mut cases, mut phases) = (0, 0);
    for line in on.lines().filter_map(|l| l.strip_prefix("[cases] ")) {
        if line.starts_with("case ") {
            let (_, rest) = line.split_once("): ").expect("the path in brackets");
            cases += steps(rest.split(" steps").next().expect("the steps"));
        } else if let Some(count) = line.trim_start().split("  ").next()
            && count.starts_with(|c: char| c.is_ascii_digit())
        {
            phases += steps(count);
        }
    }
    assert!(cases > 0, "{on}");
    assert_eq!(cases, phases, "{on}");

    assert!(!run(Some("NoSuchDeclaration")).contains("[cases]"));
    assert!(!run(None).contains("[cases]"));
}

/// Runs `check --timings=all` in `dir` with `env`, and gives the evaluation
/// steps of `declaration` and standard error.
fn steps_of(dir: &Path, args: &[&str], env: &[(&str, &str)], declaration: &str) -> (u64, String) {
    let out = Command::new(env!("CARGO_BIN_EXE_stitchwort"))
        .args(["check", FRESH, "--timings=all"])
        .args(args)
        .envs(env.iter().copied())
        .current_dir(dir)
        .fresh_output();
    let stderr = String::from_utf8_lossy(&out.stderr).into_owned();
    assert!(out.status.success(), "check failed:\n{stderr}");
    let text = format!("{}{stderr}", String::from_utf8_lossy(&out.stdout));
    let steps = (text.lines())
        .map(|line| line.split_whitespace().collect::<Vec<_>>())
        .find(|words| words.len() > 5 && words[0].ends_with(declaration))
        .unwrap_or_else(|| panic!("no steps of {declaration}:\n{text}"))[4]
        .parse()
        .expect("a count of steps");
    (steps, stderr)
}

/// What a trace prints is read back outside the steps of the check: a search
/// has few of them, and a proof accepted without the trace failed with it
/// (SW-8581). Nor does a value keep what the trace unfolded it to, which saved
/// the check steps: `ieeeLtLe` took 1,274 fewer and `getOk` 3,214. Nor does an
/// instance that a text searches for, and takes back, have what the check had
/// worked out made again, which cost `copyKeeps` 4,655 more (SW-8889).
#[test]
fn a_trace_is_not_counted_in_the_steps() {
    let examples = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples/accept");
    let decided = "rewrite-under-decided-ne-if.sw";
    let cases = [
        ("STITCHWORT_TRACE_MATCH", decided, "mkOk"),
        ("STITCHWORT_TRACE_CASES", "cases-bool.sw", "orComm"),
        ("STITCHWORT_TRACE_CASES", "cases-bool.sw", "ieeeLtLe"),
        (
            "STITCHWORT_TRACE_CASES",
            "cases-reads-whole.sw",
            "copyKeeps",
        ),
        ("STITCHWORT_TRACE_UNIFY", decided, "getOk"),
    ];
    for (switch, file, declaration) in cases {
        let run = |only: &str| steps_of(&examples, &[file], &[(switch, only)], declaration);
        // The first run may find the library not cached yet, which changes
        // the count.
        run("NoSuchDeclaration");
        let (without, _) = run("NoSuchDeclaration");
        let (with, stderr) = run(declaration);
        assert!(
            stderr.contains("\n[") || stderr.starts_with('['),
            "{switch} printed nothing:\n{stderr}"
        );
        assert_eq!(with, without, "{switch}: the steps of {declaration}");
    }
}

/// `STITCHWORT_MATCH_METRICS` says how many steps the late search for a
/// `match`'s scrutinee took and may take: where it runs out, the arms' errors
/// don't say so (SW-8581).
#[test]
fn the_steps_of_the_late_search_are_printed() {
    let examples = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples/accept");
    let out = Command::new(env!("CARGO_BIN_EXE_stitchwort"))
        .args(["check", FRESH, "match-saved-write-of-wide-table.sw"])
        .env("STITCHWORT_MATCH_METRICS", "1")
        .current_dir(&examples)
        .fresh_output();
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(out.status.success(), "{stderr}");
    let line = (stderr.lines())
        .find(|line| line.starts_with("match-late-search: "))
        .unwrap_or_else(|| panic!("no steps of the late search:\n{stderr}"));
    assert!(
        line.contains(" steps of ") && line.contains(" allowed at="),
        "{line}"
    );
}

/// Each case of a `cases` that closed the goal is said to be closed, split or
/// gone on from, also where a decision or an implication applied to a part of
/// a hypothesis closed it (SW-8218).
#[test]
fn traces_what_closed_a_case_whatever_did() {
    let dir = TempFolder::new("stitchwort-closed-cases");
    let file = dir.join("closed.sw");
    let program = "import Std (Eq, List, Nat)\n\n\
        type Key = | K0 | K1 | K2\n\n\
        theorem applied ∀ (p q: Prop) (f: p → q) (h: p ∧ 1 = 1): q := cases\n\n\
        theorem decided: K1 ∈ [K0, K1, K2] := cases\n";
    std::fs::write(&file, program).expect("the program written");
    let traced = |name: &str| {
        let out = Command::new(env!("CARGO_BIN_EXE_stitchwort"))
            .args(["check", FRESH])
            .arg(&file)
            .env("STITCHWORT_TRACE_CASES", name)
            .fresh_output();
        let stderr = String::from_utf8_lossy(&out.stderr).into_owned();
        assert!(out.status.success(), "{stderr}");
        assert!(stderr.contains(" closed the goal: "), "{stderr}");
        assert!(!stderr.contains("; not closed"), "{stderr}");
        stderr
    };
    let applied = traced("applied");
    assert!(
        applied.contains("; closed (apply an implication)"),
        "{applied}"
    );
    let decided = traced("decided");
    assert!(decided.contains("; closed (by decision)"), "{decided}");
}

/// `STITCHWORT_TRACE_CASES` gives the error of a rewrite past a sealed call
/// that failed, which `cases` drops (SW-8567): here the type of `badge`
/// mentions the call, so the goal can't be rewritten without it.
#[test]
fn traces_why_a_rewrite_past_a_sealed_call_failed() {
    let dir = TempFolder::new("stitchwort-past-seal");
    std::fs::create_dir_all(dir.join("src")).expect("create temp dir");
    let write = |name: &str, text: &str| std::fs::write(dir.join(name), text).expect("write");
    write("stitchwort.yaml", "sources: [src]\n");
    write(
        "src/Rooms.sw",
        "namespace Rooms\n\nimport Std (Eq, Nat)\n\n\
         abstract type Pass = { number: Nat }\n\n\
         def Pass.capped (most n: Nat): Nat := if n <= most then n else most\n\n\
         theorem Pass.cappedIs ∀ (most n: Nat): \
         Pass.capped most n = (if n <= most then n else most) := byComputing\n",
    );
    write(
        "src/Visits.sw",
        "namespace Visits\n\nimport Rooms (Pass)\nimport Std (Bool, Eq, Nat)\n\n\
         def Badge: Nat → Type\n  | Zero => Nat\n  | Succ _ => Bool\n\n\
         def worth: ∀ (n: Nat) => Badge n → Nat\n  | Zero, badge => badge\n  \
         | Succ _, badge => if badge then 1 else 0\n\n\
         theorem stuck ∀ (most n: Nat) (badge: Badge (Pass.capped most n)): \
         worth (Pass.capped most n) badge = 2 := cases\n",
    );
    let out = Command::new(env!("CARGO_BIN_EXE_stitchwort"))
        .args(["check", FRESH])
        .env("STITCHWORT_TRACE_CASES", "stuck")
        .current_dir(&dir)
        .fresh_output();
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        stderr.contains(
            "[cases]   the rewrite past the sealed Pass.capped most n failed: E-REWRITE-MOTIVE: "
        ),
        "{stderr}"
    );
    assert!(
        stderr.contains("[cases]     the checker says: type mismatch"),
        "{stderr}"
    );
}

/// A `cases` that passes its limit in one case doesn't go on to the next, not
/// even for its errors, as a `match` that ran out does: what it met there would
/// decide which tries come after and which error is told (SW-8957).
#[test]
fn a_cases_past_its_limit_looks_at_no_further_case() {
    let dir = TempFolder::new("stitchwort-dear-case");
    let file = dir.join("dear.sw");
    let program = "import Std (List, Nat)\n\n\
        def slow (n: Nat): Nat := match n with\n  | 0 => 0\n  | Succ k => slow k\n\n\
        theorem dear (n: Nat) (xs: List Nat): \
        (match xs with | [] => slow 40000 | [x, .._] => x) = n := cases xs\n";
    std::fs::write(&file, program).expect("the program written");
    let out = Command::new(env!("CARGO_BIN_EXE_stitchwort"))
        .args(["check", FRESH])
        .arg(&file)
        .env("STITCHWORT_TRACE_CASES", "dear")
        .env("STITCHWORT_CASES_STEPS", "1")
        .fresh_output();
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(stderr.contains("[E-CASES-BUDGET]"), "{stderr}");
    assert!(stderr.contains("[cases] case 2 (xs = []): "), "{stderr}");
    assert!(!stderr.contains("[cases] case 3 "), "{stderr}");
}

/// A chain `rewrite o0 then rewrite o1 then …` over `if`s inside one
/// another, on different tests, that fails at its end makes as many searches
/// as it has rules, times a constant: no level runs the rest of the chain a
/// second time (SW-7927 did at first, and nine levels made 78 times the
/// searches of three). Counted in searches, not seconds.
#[test]
fn a_failing_chain_of_rewrites_over_nested_ifs_searches_once_a_level() {
    let dir = TempFolder::new("stitchwort-if-chain");
    let searches = |levels: usize, last: &str| {
        let each = |f: &dyn Fn(usize) -> String, between: &str| {
            (0..levels).map(f).collect::<Vec<_>>().join(between)
        };
        let fields = each(&|i| format!("a{i}: Nat"), ", ");
        let proofs = each(&|i| format!("o{i}: a{i} ≤ 5"), ", ");
        let names = each(&|i| format!("a{i}"), " ");
        let record = format!(
            "{}, {}",
            each(&|i| format!("a{i}"), ", "),
            each(&|i| format!("o{i}"), ", ")
        );
        let opened = each(&|i| format!("(if o{i}: a{i} ≤ 5 then "), "");
        let closed = " else None)".repeat(levels);
        let hypotheses = each(&|i| format!("(o{i}: a{i} ≤ 5)"), " ");
        let chain = (0..levels - 1)
            .map(|i| format!("rewrite o{i} then "))
            .collect::<String>();
        let source = format!(
            "type R = {{ {fields}, {proofs} }}\n\n\
             def R.read ({names}: Nat): Option R := {opened}Some {{ {record} }}{closed}\n\n\
             theorem bad ∀ ({names}: Nat) {hypotheses}: R.read {names} = None := \
             {chain}rewrite {last}o{}{}\n",
            levels - 1,
            if last.is_empty() { "" } else { "]" },
        );
        let path = dir.join(format!("chain{levels}{}.sw", last.len()));
        std::fs::write(&path, source).expect("write source");
        let out = Command::new(env!("CARGO_BIN_EXE_stitchwort"))
            .args(["check", "--no-cache"])
            .arg(&path)
            .env("STITCHWORT_TRACE_REWRITE", "bad")
            .output()
            .expect("run stitchwort");
        let stderr = String::from_utf8_lossy(&out.stderr).into_owned();
        assert!(
            !out.status.success(),
            "a false statement checked:\n{stderr}"
        );
        assert!(stderr.contains("1 error: in `bad`"), "{stderr}");
        stderr.matches("[rewrite] attempt").count()
    };
    for last in ["", "repeatedly ["] {
        let (three, nine) = (searches(3, last), searches(9, last));
        assert!(three > 0, "no search traced");
        assert!(
            nine <= 6 * three,
            "{nine} searches for nine levels against {three} for three (last rule `{last}…`)"
        );
    }
}

/// A failing chain `rewrite … then rewrite … then …` whose every level took
/// a place that fits only by computing while another fits as written (each
/// would be tried again at that place, SW-7943) makes a constant times as
/// many searches as it has rules: no second try runs inside another, and a
/// chain shares a fixed number of them. Counted in searches, not seconds.
#[test]
fn a_failing_chain_of_rewrites_with_other_places_searches_once_a_level() {
    let dir = TempFolder::new("stitchwort-place-chain");
    let searches = |levels: usize| {
        let chain = "rewrite List.sumCons then ".repeat(levels - 1);
        let source = format!(
            "import Std (List)\n\n\
             theorem bad ∀ (x: Nat) (xs: List Nat): [x, ..xs].sum + 1 = [1, ..xs].sum + x + 1 := \
             rewrite List.sumCons, List.sumCons then {chain}arithmetic\n"
        );
        let path = dir.join(format!("chain{levels}.sw"));
        std::fs::write(&path, source).expect("write source");
        let out = Command::new(env!("CARGO_BIN_EXE_stitchwort"))
            .args(["check", "--no-cache"])
            .arg(&path)
            .env("STITCHWORT_TRACE_REWRITE", "bad")
            .output()
            .expect("run stitchwort");
        let stderr = String::from_utf8_lossy(&out.stderr).into_owned();
        assert!(
            !out.status.success(),
            "a false statement checked:\n{stderr}"
        );
        assert!(stderr.contains("1 error: in `bad`"), "{stderr}");
        assert_eq!(stderr.matches("only by computing").count(), 1, "{stderr}");
        stderr.matches("[rewrite] attempt").count()
    };
    let (three, nine) = (searches(3), searches(9));
    assert!(three > 0, "no search traced");
    assert!(
        nine <= 4 * three,
        "{nine} searches for nine levels against {three} for three"
    );
}

/// `STITCHWORT_DUMP_KERNEL_RAW=1` prints the dumped terms without sugar: a
/// decided `if` shows as its helper's call, not `if … then … else …`
/// (SW-7023).
#[test]
fn dumps_a_decided_if_as_its_helper_call_in_raw_mode() {
    let dir = TempFolder::new("stitchwort-kernel-raw");
    let path = dir.join("raw.sw");
    std::fs::write(&path, "def pick (n: Nat): Nat := if n != 1 then 2 else 3\n")
        .expect("write source");
    let run = |raw: bool| {
        let mut command = Command::new(env!("CARGO_BIN_EXE_stitchwort"));
        command
            .args(["check", "--no-cache"])
            .arg(&path)
            .env("STITCHWORT_DUMP_KERNEL", "Main.pick");
        if raw {
            command.env("STITCHWORT_DUMP_KERNEL_RAW", "1");
        } else {
            command.env_remove("STITCHWORT_DUMP_KERNEL_RAW");
        }
        let out = command.output().expect("run stitchwort");
        let stderr = String::from_utf8_lossy(&out.stderr).into_owned();
        assert!(out.status.success(), "check failed:\n{stderr}");
        stderr
    };
    let plain = run(false);
    assert!(plain.contains("if n ≠ 1 then"), "{plain}");
    let raw = run(true);
    assert!(raw.contains("kernel dump: Main.pick"), "{raw}");
    assert!(!raw.contains(" then "), "{raw}");
    assert!(
        raw.contains(
            "value: n => Decidable.elim (Decidable.not (Nat.decEq n 1)) (_ => 2) (_ => 3)"
        ),
        "{raw}"
    );
}

/// `STITCHWORT_TRACE_UNIFY` must not read a recorded type back outside the
/// context it was recorded in: that panicked on a dependent result type with
/// an effect row (SW-5814).
#[test]
fn trace_unification_does_not_panic_out_of_context() {
    let dir = TempFolder::new("stitchwort-trace-deep");
    let path = dir.join("deep.sw");
    std::fs::write(
        &path,
        "import Std (Vec)\n\n\
         def applyIn (f: a → {e} b) (x: a): {e} b := f x\n\n\
         def threeZeros: Vec Nat 3 := applyIn (n => Vec.replicate 3 n) 0\n",
    )
    .expect("write source");

    let out = Command::new(env!("CARGO_BIN_EXE_stitchwort"))
        .args(["check", "--no-cache"])
        .arg(&path)
        .env("STITCHWORT_TRACE_UNIFY", "1")
        .output()
        .expect("run stitchwort");
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(out.status.success(), "check failed:\n{stderr}");
    assert!(stderr.contains("[unify] "), "no trace:\n{stderr}");
    assert!(!stderr.contains("panicked"), "{stderr}");
}

/// What `stitchwort check` prints on standard error for the example `name`
/// with `value` for the switch `var`, or without it.
fn traced(name: &str, var: &str, value: Option<&str>) -> String {
    let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../examples")
        .join(name);
    let mut command = Command::new(env!("CARGO_BIN_EXE_stitchwort"));
    command.args(["check", FRESH]).arg(&path);
    if let Some(value) = value {
        command.env(var, value);
    }
    String::from_utf8_lossy(&command.fresh_output().stderr).into_owned()
}

/// `STITCHWORT_TRACE_NEAR` prints what the search for what a goal has in place
/// of a `match`'s scrutinee looked at and how each comparison came out, only
/// while a declaration matching the filter is checked (SW-8857).
#[test]
fn traces_the_search_for_a_near_miss_only_when_asked() {
    let var = "STITCHWORT_TRACE_NEAR";
    let run = |value| traced("reject/match-near-call.sw", var, value);
    let on = run(Some("pickIsZero"));
    for line in [
        "[near] scrutinee at ",
        "[near]   goal of 12 nodes: ",
        "[near]     look rows _ row with the goal's look rows False row: fits",
        "[near]       but its arguments differ: equal only once computed",
        "[near]   nothing to say: the goal has the scrutinee",
        "[near]   found something in ",
    ] {
        assert!(on.contains(line), "no `{line}`:\n{on}");
    }
    let off = run(None);
    assert!(!off.contains("[near]"), "{off}");
    assert!(!run(Some("NoSuchDeclaration")).contains("[near]"));
    // The trace changes nothing of what the error says.
    let said = |text: &str| -> Vec<String> {
        let lines = text.lines().filter(|line| !line.starts_with("[near]"));
        lines.map(str::to_string).collect()
    };
    assert_eq!(said(&on), said(&off));
}

/// `STITCHWORT_TRACE_NEAR` says that a search ran out, and of what (SW-8857).
#[test]
fn traces_why_the_search_for_a_near_miss_gave_up() {
    let on = traced(
        "reject/match-near-goal-too-large.sw",
        "STITCHWORT_TRACE_NEAR",
        Some("1"),
    );
    assert!(on.contains("[near]   goal too large to read: "), "{on}");
}

/// `STITCHWORT_TRACE_ERRORS` prints where in the compiler each error, note and
/// hint is made, and where one is left out, only while a declaration matching
/// the filter is checked (SW-8942).
#[test]
fn traces_where_errors_are_made_and_left_out_only_when_asked() {
    let var = "STITCHWORT_TRACE_ERRORS";
    let run = |value| traced("reject/match-near-call.sw", var, value);
    let on = run(Some("pickIsZero"));
    for line in [
        "[errors] E-REFL made at crates/elab/src/",
        "[errors]   by check::",
        "[errors]   E-REFL is at ",
        "[errors]   E-REFL note: computing the left side gives ",
        "[errors] dropped, left out: W-MATCH-NOT-FOUND at ",
    ] {
        assert!(on.contains(line), "no `{line}`:\n{on}");
    }
    assert!(!run(None).contains("[errors]"));
    assert!(!run(Some("NoSuchDeclaration")).contains("[errors]"));
}

/// `STITCHWORT_TRACE_CALLERS` is how many functions each message made is said
/// to be asked for by: six without it, or if it isn't a number (SW-9139).
#[test]
fn the_error_trace_names_as_many_callers_as_asked_for() {
    let most = |asked: Option<&str>| {
        let mut command = Command::new(env!("CARGO_BIN_EXE_stitchwort"));
        command
            .args(["check", FRESH, "reject/match-near-call.sw"])
            .current_dir(concat!(env!("CARGO_MANIFEST_DIR"), "/../../examples"))
            .env("STITCHWORT_TRACE_ERRORS", "pickIsZero")
            .env_remove("STITCHWORT_TRACE_CALLERS");
        if let Some(asked) = asked {
            command.env("STITCHWORT_TRACE_CALLERS", asked);
        }
        let out = command.fresh_output();
        let stderr = String::from_utf8_lossy(&out.stderr).into_owned();
        (stderr.lines())
            .filter_map(|line| line.strip_prefix("[errors]   by "))
            .map(|line| line.split(" < ").count())
            .max()
            .unwrap_or_else(|| panic!("no callers:\n{stderr}"))
    };
    assert_eq!(most(None), 6);
    assert_eq!(most(Some("many")), 6);
    assert_eq!(most(Some("2")), 2);
    assert_eq!(most(Some("12")), 12);
}

/// `STITCHWORT_TRACE_CASES` says what each attempt of a `cases` failed with, and
/// which of them the `cases` gives (SW-8942).
#[test]
fn traces_which_failure_a_cases_gives() {
    let on = traced(
        "reject/cases-or-hypothesis-open.sw",
        "STITCHWORT_TRACE_CASES",
        Some("1"),
    );
    let after = |start: &str| {
        let line = on.lines().find(|line| line.starts_with(start));
        let line = line.unwrap_or_else(|| panic!("no `{start}`:\n{on}"));
        line[start.len()..].to_string()
    };
    let first = after("[cases] attempt (`∨` first) failed: ");
    let second = after("[cases] attempt (the goal first) failed: ");
    assert_ne!(first, second);
    assert_eq!(after("[cases] gives: "), first);
    // How much each had, and how it ended (SW-8968).
    let took = after("[cases] attempt (`∨` first) didn't close it: ");
    assert!(took.contains(" steps of the "), "{took}");
}

/// `STITCHWORT_RETRY_METRICS=trace` has a method call's second try, by dot
/// notation, and the error that it came to (SW-8764).
#[test]
fn traces_the_second_try_of_a_method_call() {
    let dir = TempFolder::new("stitchwort-dot-retry");
    let file = dir.join("dot.sw");
    let program = "import Std (List, Nat)\n\ndef bad (xs: List Nat): List Nat := xs.append 3\n";
    std::fs::write(&file, program).expect("the program written");
    let out = Command::new(env!("CARGO_BIN_EXE_stitchwort"))
        .args(["check", FRESH])
        .arg(&file)
        .env("STITCHWORT_RETRY_METRICS", "trace")
        .fresh_output();
    let stderr = String::from_utf8_lossy(&out.stderr);
    for line in [
        "retry dot_notation: fired at ",
        "retry dot_notation: failed again E-TYPE-MISMATCH at ",
    ] {
        assert!(stderr.contains(line), "no `{line}`:\n{stderr}");
    }
}
