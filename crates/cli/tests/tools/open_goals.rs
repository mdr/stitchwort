//! Open goals (`?`) warn by default (D3817) and are errors under `--strict`
//! or `check: open-goals: error` in `stitchwort.yaml` (SW-2762, D3489,
//! SW-5253), end to end: `check` reports open goals as warnings, `audit`
//! fails what relies on one either way, `test` runs tests until they reach a `?` and fails those that do
//! (D3777), and a bad value is a project-file error. What uses an open goal is
//! checked assuming it holds, and stays unfinished (SW-2805). `run` runs a
//! program until it reaches a `?` (D3777).

use std::path::Path;
use std::process::{Command, Output};

use crate::library::{FRESH, Fresh as _};
use crate::temp_folder::TempFolder;

fn stitchwort(cwd: &Path, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_stitchwort"))
        .args(args)
        .arg(FRESH)
        .current_dir(cwd)
        .fresh_output()
}

/// A project whose `yaml` is `stitchwort.yaml`, with one finished theorem, one
/// with an open goal, and a test that uses the open one.
fn project(name: &str, yaml: &str) -> TempFolder {
    let dir = TempFolder::new(&format!("stitchwort-goals-{name}"));
    std::fs::create_dir_all(dir.join("src")).unwrap();
    std::fs::write(dir.join("stitchwort.yaml"), yaml).unwrap();
    std::fs::write(
        dir.join("src/a.sw"),
        "namespace Book\n\n\
         theorem done (n: Nat): n + 0 = n := arithmetic\n\n\
         theorem exercise (n: Nat): 0 + n = n := ?\n\n\
         def two: Nat := ?\n",
    )
    .unwrap();
    dir
}

fn text(bytes: &[u8]) -> String {
    String::from_utf8_lossy(bytes).to_string()
}

#[test]
fn warn_reports_open_goals_as_warnings_and_passes() {
    let dir = project("warn", "check:\n  open-goals: warn\n");
    let out = stitchwort(&dir, &["check"]);
    let stderr = text(&out.stderr);
    assert_eq!(out.status.code(), Some(0), "{stderr}");
    assert!(stderr.contains("[GOAL] Warning: in `exercise`"), "{stderr}");
    assert!(stderr.contains("[GOAL] Warning: in `two`"), "{stderr}");
    // SW-4443: the goal as written, then what it computes to.
    assert!(
        stderr.contains("⊢ 0 + n = n") && stderr.contains("computes to n = n"),
        "{stderr}"
    );
    assert!(
        stderr.contains("2 goals open, reported as warnings"),
        "{stderr}"
    );
}

/// A goal at an arm of a `match` that takes a proof written in its goal out
/// as a variable shows the proof as written in what it computes to (`h n`),
/// not by the compiler-made variable's name, which reads as a bare `proof`
/// (SW-6922).
#[test]
fn a_goal_at_an_arm_shows_a_taken_out_proof_as_written() {
    let dir = project("taken", "check:\n  open-goals: warn\n");
    std::fs::write(
        dir.join("src/a.sw"),
        "namespace Book\n\n\
         import Std (Option, Void)\n\n\
         theorem withTerm ∀ (f: Nat → Option Nat) (h: ∀ (k: Nat) => f k ≠ None) (n: Nat):\n    \
         Some ((f n).get (h n)) = f n :=\n  \
         match f n with\n    \
         | None => ?\n    \
         | Some k => ?\n",
    )
    .unwrap();
    let out = stitchwort(&dir, &["check"]);
    let stderr = text(&out.stderr);
    assert_eq!(out.status.code(), Some(0), "{stderr}");
    assert!(
        stderr.contains("computes to Some (h n byComputing).absurd = None"),
        "{stderr}"
    );
    assert!(!stderr.contains("proof byComputing"), "{stderr}");
}

/// With no setting, open goals are warnings, and `check` passes (D3817).
#[test]
fn by_default_open_goals_are_warnings_and_the_check_passes() {
    let dir = project("default", "sources: [src]\n");
    let out = stitchwort(&dir, &["check"]);
    let single = stitchwort(&dir, &["check", "src/a.sw"]);
    for out in [out, single] {
        let stderr = text(&out.stderr);
        assert_eq!(out.status.code(), Some(0), "{stderr}");
        assert!(stderr.contains("[GOAL] Warning: in `exercise`"), "{stderr}");
        assert!(
            stderr.contains("2 goals open, reported as warnings (`--strict` or `check: open-goals: error` makes them errors)"),
            "{stderr}"
        );
    }
}

/// `open-goals: error` (or `fail`) in the project, and `--strict` on the
/// command, make an open goal fail `check`, `test` and a single-file check.
#[test]
fn error_and_fail_in_the_project_and_strict_on_the_command_fail_the_check() {
    for (name, yaml, extra) in [
        ("error", "check:\n  open-goals: error\n", None),
        ("fail", "check:\n  open-goals: fail\n", None),
        ("strict", "sources: [src]\n", Some("--strict")),
        (
            "strict-over-warn",
            "check:\n  open-goals: warn\n",
            Some("--strict"),
        ),
    ] {
        let dir = project(name, yaml);
        let flag: Vec<&str> = extra.into_iter().collect();
        let mut check = vec!["check"];
        check.extend(&flag);
        let mut test = vec!["test"];
        test.extend(&flag);
        let mut single = vec!["check"];
        single.extend(&flag);
        single.push("src/a.sw");
        let out = stitchwort(&dir, &check);
        let tested = stitchwort(&dir, &test);
        let file = stitchwort(&dir, &single);
        let stderr = text(&out.stderr);
        assert_eq!(out.status.code(), Some(1), "{name}: {stderr}");
        assert!(stderr.contains("[GOAL] Goal: in `exercise`"), "{stderr}");
        assert!(stderr.contains("2 goals open\n"), "{stderr}");
        assert_eq!(
            tested.status.code(),
            Some(1),
            "{name}: {}",
            text(&tested.stderr)
        );
        if extra.is_some() {
            assert_eq!(
                file.status.code(),
                Some(1),
                "{name}: {}",
                text(&file.stderr)
            );
        }
    }
}

/// `--strict` makes only open goals errors: another warning stays one.
#[test]
fn strict_leaves_other_warnings_alone() {
    let dir = project("strict-other", "sources: [src]\n");
    std::fs::write(
        dir.join("src/a.sw"),
        "namespace Book\n\ndef one: Nat := 1\n",
    )
    .unwrap();
    let out = stitchwort(&dir, &["check", "--strict"]);
    assert_eq!(out.status.code(), Some(0), "{}", text(&out.stderr));
}

/// `audit` fails what relies on an open goal under the default too.
#[test]
fn audit_fails_a_theorem_with_an_open_goal_under_the_default() {
    let dir = project("audit-default", "sources: [src]\n");
    let out = stitchwort(&dir, &["audit", "--no-search"]);
    let stdout = text(&out.stdout);
    assert_eq!(out.status.code(), Some(1), "{stdout}{}", text(&out.stderr));
    assert!(stdout.contains("✗ Book.exercise"), "{stdout}");
}

#[test]
fn audit_still_fails_unfinished_theorems_under_warn() {
    let dir = project("audit", "check:\n  open-goals: warn\n");
    let out = stitchwort(&dir, &["audit", "--no-search"]);
    let stdout = text(&out.stdout);
    assert_eq!(out.status.code(), Some(1), "{stdout}{}", text(&out.stderr));
    assert!(stdout.contains("✗ Book.exercise"), "{stdout}");
}

#[test]
fn a_test_that_reaches_an_open_goal_fails_under_warn() {
    let dir = project("test-warn", "check:\n  open-goals: warn\n");
    std::fs::write(
        dir.join("src/t.sw"),
        "namespace Book\n\n\
         test \"one is one\" := 1 == 1\n\n\
         test \"two is two\" := two == 2\n",
    )
    .unwrap();
    let out = stitchwort(&dir, &["test"]);
    let json = stitchwort(&dir, &["test", "--json"]);
    let stderr = text(&out.stderr);
    let stdout = text(&out.stdout);
    assert_eq!(out.status.code(), Some(1), "{stdout}{stderr}");
    assert!(stdout.contains("✓ one is one"), "{stdout}");
    assert!(
        stdout.contains("✗ two is two  ran  (reached `?` at ")
            && stdout.contains("src/a.sw:7:17 (`two` isn't written yet))"),
        "{stdout}"
    );
    assert!(stdout.contains("2 test(s): 1 passed, 1 failed"), "{stdout}");
    assert!(
        stderr.contains("2 goals open, reported as warnings"),
        "{stderr}"
    );
    let json = text(&json.stdout);
    assert_eq!(json_status(&json), Some(1), "{json}");
    assert!(json.contains(r#""outcome":"failed""#), "{json}");
    assert!(
        json.contains("reached `?` at ") && json.contains("(`two` isn't written yet)"),
        "{json}"
    );
}

/// When the `?` is only part of a declaration's body, the test says where
/// that `?` is (SW-2922).
#[test]
fn a_test_that_reaches_a_hole_inside_a_body_names_it() {
    let dir = project("test-part", "check:\n  open-goals: warn\n");
    std::fs::write(
        dir.join("src/t.sw"),
        "namespace Book\n\n\
         def part: Nat := 1 + ?\n\n\
         test \"uses part\" := part == 2\n",
    )
    .unwrap();
    let out = stitchwort(&dir, &["test"]);
    let json = stitchwort(&dir, &["test", "--json"]);
    let stdout = text(&out.stdout);
    let stderr = text(&out.stderr);
    assert_eq!(out.status.code(), Some(1), "{stdout}{stderr}");
    assert!(
        stdout.contains("✗ uses part  ran  (reached `?` at ")
            && stdout.contains("src/t.sw:3:22 (`part` isn't written yet))"),
        "{stdout}"
    );
    let json = text(&json.stdout);
    assert!(
        json.contains("reached `?` at ")
            && json.contains("src/t.sw:3:22 (`part` isn't written yet)"),
        "{json}"
    );
}

/// Matt's 2018 day 1 (D3777): a function written for one case and `?` for
/// the others. The test of the written case runs and passes; those of the
/// others run, stop at their `?` and fail, each naming it.
const PASSES: &str = "namespace Book\n\n\
     import Std (Int)\n\n\
     type Pass = { net: Int, lowest: Int, highest: Int }\n\n\
     def Pass.passesToCheck (pass: Pass): Nat := match Int.compare pass.net 0 with\n  \
       | Greater => ?\n  \
       | Equal => 1\n  \
       | Less => ?\n\n\
     def passesFor (pass: Pass): Nat := pass.passesToCheck\n\n\
     test \"no net change\" := passesFor { net = 0, lowest = 0, highest = 1 } == 1\n\n\
     test \"rising\" := passesFor { net = 3, lowest = -1, highest = 3 } == 2\n\n\
     test \"falling\" := passesFor { net = -6, lowest = -6, highest = 0 } == 2\n";

#[test]
fn a_test_runs_until_it_reaches_a_question_mark() {
    let dir = project("test-reach", "check:\n  open-goals: warn\n");
    std::fs::write(dir.join("src/p.sw"), PASSES).unwrap();
    let out = stitchwort(&dir, &["test", "Book"]);
    let stdout = text(&out.stdout);
    let stderr = text(&out.stderr);
    assert_eq!(out.status.code(), Some(1), "{stdout}{stderr}");
    assert!(stdout.contains("✓ no net change  ran\n"), "{stdout}");
    for (name, place) in [("rising", "8:16"), ("falling", "10:13")] {
        let line = (stdout.lines())
            .find(|line| line.contains(&format!("✗ {name:13}  ran  (reached `?` at ")))
            .unwrap_or_else(|| panic!("{name}: {stdout}"));
        let place = format!("/src/p.sw:{place} (`passesToCheck` isn't written yet))");
        assert!(line.ends_with(&place), "{place}\n{stdout}");
    }
    assert!(!stdout.contains("not run"), "{stdout}");
    assert!(stdout.contains("3 test(s): 1 passed, 2 failed"), "{stdout}");
}

/// A test that stops at a `?` is never cached; one that passes is cached
/// under a key that covers the goals its code mentions, so filling one of
/// them runs it again (D3777).
#[test]
fn a_stopped_test_is_never_cached_and_a_passing_one_reruns_when_a_goal_is_filled() {
    let dir = project("test-reach-cache", "check:\n  open-goals: warn\n");
    std::fs::write(dir.join("src/p.sw"), PASSES).unwrap();
    let cached = |dir: &Path| {
        let out = Command::new(env!("CARGO_BIN_EXE_stitchwort"))
            .args(["test", "Book"])
            .current_dir(dir)
            .fresh_output();
        text(&out.stdout)
    };
    let first = cached(&dir);
    let second = cached(&dir);
    std::fs::write(
        dir.join("src/p.sw"),
        PASSES.replacen("| Greater => ?", "| Greater => 2", 1),
    )
    .unwrap();
    let filled = cached(&dir);
    assert!(first.contains("✓ no net change  ran\n"), "{first}");
    assert!(second.contains("✓ no net change  cached\n"), "{second}");
    assert!(
        second.contains("✗ rising         ran  (reached `?`"),
        "{second}"
    );
    assert!(filled.contains("✓ no net change  ran\n"), "{filled}");
    assert!(filled.contains("✓ rising         ran\n"), "{filled}");
    assert!(
        filled.contains("✗ falling        ran  (reached `?`"),
        "{filled}"
    );
}

/// `run` runs a program that relies on `?`s standing for data, after a
/// warning, until it reaches one: then it stops, naming it, with status 1
/// (D3777). One that never reaches one finishes as usual.
#[test]
fn run_stops_at_a_question_mark_it_reaches() {
    let dir = project("run-reach", "sources: [src]\n");
    std::fs::write(
        dir.join("src/m.sw"),
        "namespace Book\n\n\
         import Std (Nat)\n\n\
         def half (n: Nat): Nat := match n with\n  \
           | 0 => 0\n  \
           | _ => ?\n\n\
         def main(): {IO} () :=\n  \
           IO.print \"start ${half 0}\"\n  \
           IO.print \"then ${half 1}\"\n\n\
         def fine(): {IO} () := IO.print \"half 0 = ${half 0}\"\n",
    )
    .unwrap();
    let mut runners: Vec<Vec<&str>> = vec![vec![], vec!["--reference"]];
    if Command::new("node").arg("--version").output().is_ok() {
        runners.push(vec!["--js"]);
    }
    let mut seen = Vec::new();
    for runner in runners {
        let run = |name: &str| {
            let mut args = vec!["run"];
            args.extend(&runner);
            args.push(name);
            stitchwort(&dir, &args)
        };
        let out = run("Book.main");
        let (stdout, stderr) = (text(&out.stdout), text(&out.stderr));
        seen.push((
            runner.clone(),
            out.status.code(),
            stdout.clone(),
            stderr.clone(),
        ));
        assert_eq!(out.status.code(), Some(1), "{runner:?}: {stdout}{stderr}");
        assert_eq!(stdout, "start 0\n", "{runner:?}: {stderr}");
        assert!(
            stderr.contains("warning: this program contains 1 hole: `half`'s (")
                && stderr.contains("/src/m.sw:7:10); all stand for data"),
            "{runner:?}: {stderr}"
        );
        assert!(
            stderr.contains("[E-UNREACHABLE] Error: reached `?` at ")
                && stderr.contains("/src/m.sw:7:10 (`half` isn't written yet)")
                && stderr.contains("this `?` was reached"),
            "{runner:?}: {stderr}"
        );
        let out = run("Book.fine");
        let (stdout, stderr) = (text(&out.stdout), text(&out.stderr));
        assert_eq!(out.status.code(), Some(0), "{runner:?}: {stdout}{stderr}");
        assert_eq!(stdout, "half 0 = 0\n", "{runner:?}: {stderr}");
    }
    assert!(seen.len() >= 2, "{seen:?}");
}

/// `eval` the same: a value that needs a `?` stops there.
#[test]
fn eval_stops_at_a_question_mark_it_reaches() {
    let dir = TempFolder::new("stitchwort-goals-eval");
    std::fs::write(
        dir.join("half.sw"),
        "def half (n: Nat): Nat := match n with\n  | 0 => 0\n  | _ => ?\n",
    )
    .unwrap();
    let written = stitchwort(&dir, &["eval", "half.sw", "half 0"]);
    let reached = stitchwort(&dir, &["eval", "half.sw", "half 1 + 1"]);
    assert_eq!(
        text(&written.stdout).trim(),
        "0: Nat",
        "{}",
        text(&written.stderr)
    );
    let stderr = text(&reached.stderr);
    assert_eq!(reached.status.code(), Some(1), "{stderr}");
    assert!(
        stderr.contains("[E-UNREACHABLE] Error: reached a `?`: `half` isn't written yet"),
        "{stderr}"
    );
}

/// A program that relies on `?`s runs and builds with a warning (D3818): one
/// that doesn't reach a hole standing for data finishes (a proof's hole is
/// erased), one that does stops with the test's message and a non-zero
/// status, on the interpreter, in native code and under `--js`; `--strict`
/// refuses both.
#[test]
fn run_and_build_go_ahead_with_holes_and_stop_where_one_is_reached() {
    let dir = project("run-build", "sources: [src]\n");
    std::fs::write(
        dir.join("src/m.sw"),
        "namespace Prog\n\n\
         import Std (Nat)\n\n\
         def half (n: Nat): Nat := match n with\n  \
           | 0 => 0\n  \
           | _ => ?\n\n\
         theorem same (n: Nat): 0 + n = n := ?\n\n\
         def next (n: Nat) (h: 0 + n = n): Nat := n + 1\n\n\
         def main(): {IO} () :=\n  \
           IO.print \"start ${half 0}\"\n  \
           IO.print \"then ${half 1}\"\n\n\
         def fine(): {IO} () := IO.print \"${half 0} ${next 2 (same 2)}\"\n",
    )
    .unwrap();
    let mut runners: Vec<Vec<&str>> = vec![vec![], vec!["--reference"]];
    if Command::new("node").arg("--version").output().is_ok() {
        runners.push(vec!["--js"]);
    }
    for runner in runners {
        let run = |name: &str| {
            let mut args = vec!["run"];
            args.extend(&runner);
            args.push(name);
            stitchwort(&dir, &args)
        };
        let fine = run("Prog.fine");
        let (stdout, stderr) = (text(&fine.stdout), text(&fine.stderr));
        assert_eq!(fine.status.code(), Some(0), "{runner:?}: {stderr}");
        assert_eq!(stdout, "0 3\n", "{runner:?}: {stderr}");
        assert!(
            stderr.contains("warning: this program contains 2 holes"),
            "{runner:?}: {stderr}"
        );
    }
    // A built executable stops the same way, with the same message.
    if Command::new("cc").arg("--version").output().is_ok() {
        for (entry, ok) in [("Prog.fine", true), ("Prog.main", false)] {
            let exe = dir.join(format!("built-{entry}"));
            let built = stitchwort(&dir, &["build", entry, "-o", exe.to_str().unwrap()]);
            assert!(built.status.success(), "{entry}: {}", text(&built.stderr));
            assert!(
                text(&built.stderr).contains("this program contains"),
                "{entry}"
            );
            let ran = Command::new(&exe).output().expect("run the executable");
            let (stdout, stderr) = (text(&ran.stdout), text(&ran.stderr));
            assert_eq!(ran.status.success(), ok, "{entry}: {stdout}{stderr}");
            if ok {
                assert_eq!(stdout, "0 3\n");
            } else {
                assert_eq!(stdout, "start 0\n", "{stderr}");
                assert!(
                    stderr.contains("reached `?` at ")
                        && stderr.contains("/src/m.sw:7:10 (`half` isn't written yet)"),
                    "{stderr}"
                );
            }
        }
    }
    let strict_run = stitchwort(&dir, &["run", "--strict", "Prog.fine"]);
    let strict_build = stitchwort(&dir, &["build", "--strict", "Prog.fine"]);
    for (what, out) in [("run", strict_run), ("build", strict_build)] {
        let stderr = text(&out.stderr);
        assert_eq!(out.status.code(), Some(1), "{what}: {stderr}");
        assert!(stderr.contains("nothing was"), "{what}: {stderr}");
    }
}

/// A cast along a proof that relies on a `?` (here of a false equation)
/// stops the run where it's reached, naming that `?`, instead of treating
/// `7` as a `Bool`; a run that doesn't reach it finishes (D3820). So does
/// one whose proof the analysis can't trace (taken out of a constructor's
/// field, or passed to a function held in a variable), while a cast along a
/// closed proof that relies on no `?` runs. On the interpreter, the
/// reference evaluator, in native code and under `--js`.
#[test]
fn a_cast_along_a_hole_stops_the_run_where_it_is_reached() {
    let dir = project("run-cast", "sources: [src]\n");
    std::fs::write(
        dir.join("src/m.sw"),
        "namespace Prog\n\n\
         theorem natIsBool: Nat = Bool := ?\n\n\
         def cast (h: Nat = Bool) (n: Nat): Bool := J (t p => t) n h\n\n\
         def pick (n: Nat): Bool := if n == 0 then cast natIsBool 7 else n > 3\n\n\
         type Box = | MkBox (h: Nat = Bool)\n\n\
         def unbox (b: Box) (n: Nat): Bool := match b with\n  \
           | MkBox h => J (t p => t) n h\n\n\
         def apply (f: (Nat = Bool) -> Nat -> Bool) (n: Nat): Bool := f natIsBool n\n\n\
         theorem natIsNat: Nat = Nat := byComputing\n\n\
         def same (h: Nat = Nat) (n: Nat): Nat := J (t p => t) n h\n\n\
         def reached(): {IO} () := if cast natIsBool 7 then IO.print \"a\" else IO.print \"b\"\n\n\
         def field(): {IO} () := if unbox (MkBox natIsBool) 7 then IO.print \"a\" else IO.print \"b\"\n\n\
         def held(): {IO} () := if apply cast 7 then IO.print \"a\" else IO.print \"b\"\n\n\
         def untaken(): {IO} () := if pick 5 then IO.print \"big\" else IO.print \"small\"\n\n\
         def sound(): {IO} () := IO.print \"${same natIsNat 4}\"\n",
    )
    .unwrap();
    let stopped = |what: &str, stderr: &str| {
        assert!(
            stderr.contains("reached `?` at ")
                && stderr.contains("src/m.sw:3:34 (`natIsBool` isn't written yet)"),
            "{what}: {stderr}"
        );
    };
    let runs = [("Prog.untaken", "big\n"), ("Prog.sound", "4\n")];
    let stops = ["Prog.reached", "Prog.field", "Prog.held"];
    let mut runners: Vec<Vec<&str>> = vec![vec![], vec!["--reference"]];
    if Command::new("node").arg("--version").output().is_ok() {
        runners.push(vec!["--js"]);
    }
    for runner in runners {
        let run = |name: &str| {
            let mut args = vec!["run"];
            args.extend(&runner);
            args.push(name);
            stitchwort(&dir, &args)
        };
        for (entry, expected) in runs {
            let out = run(entry);
            let stderr = text(&out.stderr);
            assert_eq!(out.status.code(), Some(0), "{runner:?} {entry}: {stderr}");
            assert_eq!(text(&out.stdout), expected, "{runner:?} {entry}: {stderr}");
        }
        for entry in stops {
            let out = run(entry);
            let stderr = text(&out.stderr);
            assert_eq!(out.status.code(), Some(1), "{runner:?} {entry}: {stderr}");
            assert_eq!(text(&out.stdout), "", "{runner:?} {entry}: {stderr}");
            stopped(&format!("{runner:?} {entry}"), &stderr);
        }
    }
    if Command::new("cc").arg("--version").output().is_ok() {
        let all = (runs.iter().map(|(e, out)| (*e, Some(*out)))).chain(stops.map(|e| (e, None)));
        for (entry, expected) in all {
            let exe = dir.join(format!("built-{entry}"));
            let built = stitchwort(&dir, &["build", entry, "-o", exe.to_str().unwrap()]);
            assert!(built.status.success(), "{entry}: {}", text(&built.stderr));
            let ran = Command::new(&exe).output().expect("run the executable");
            let (stdout, stderr) = (text(&ran.stdout), text(&ran.stderr));
            assert_eq!(
                ran.status.success(),
                expected.is_some(),
                "{entry}: {stdout}{stderr}"
            );
            match expected {
                Some(out) => assert_eq!(stdout, out, "{entry}"),
                None => {
                    assert_eq!(stdout, "", "{entry}: {stderr}");
                    stopped(entry, &stderr);
                }
            }
        }
    }
}

/// Two casts along a `?`'s proof that stop the run too (SW-5715): one whose
/// proof leaves a record inside a definition or a theorem (`proofOf box`),
/// and a `match` on a proof of an equality of the user's own, which is a
/// cast with no `J`. Their neighbours run: a cast whose proof goes through
/// a lemma applied to plain data, and a `match` on a proof that relies on
/// no `?`. On the interpreter, the reference evaluator, in native code and
/// under `--js`.
#[test]
fn a_cast_through_a_definition_or_by_a_match_stops_the_run() {
    let dir = project("run-cast-shapes", "sources: [src]\n");
    std::fs::write(
        dir.join("src/m.sw"),
        "namespace Through\n\n\
         theorem natIsBool: Nat = Bool := ?\n\n\
         type Box = | MkBox (h: Nat = Bool)\n\n\
         def proofOf (b: Box): Nat = Bool := match b with\n  \
           | MkBox h => h\n\n\
         def via (b: Box) (n: Nat): Bool := J (t p => t) n (proofOf b)\n\n\
         theorem proofOfT ∀ (b: Box): Nat = Bool := match b with\n  \
           | MkBox h => h\n\n\
         def viaT (b: Box) (n: Nat): Bool := J (t p => t) n (proofOfT b)\n\n\
         theorem natIsNat (k: Nat): Nat = Nat := byComputing\n\n\
         def same (k: Nat) (n: Nat): Nat := J (t p => t) n (natIsNat k)\n\n\
         def viaDef(): {IO} () := if via (MkBox natIsBool) 7 then IO.print \"a\" else IO.print \"b\"\n\n\
         def viaTheorem(): {IO} () := if viaT (MkBox natIsBool) 7 then IO.print \"a\" else IO.print \"b\"\n\n\
         def shown(): {IO} () := IO.print \"${via (MkBox natIsBool) 7}\"\n\n\
         def sound(): {IO} () := IO.print \"${same 2 4}\"\n",
    )
    .unwrap();
    std::fs::write(
        dir.join("src/n.sw"),
        "namespace Matched\n\n\
         type Same (a: Type): Type → Prop =\n  \
           | Here: Same a a\n\n\
         theorem natIsBool: Same Nat Bool := ?\n\n\
         def carry [a b: Type] (h: Same a b) (x: a): b := match h with\n  \
           | Here => x\n\n\
         theorem natIsNat: Same Nat Nat := Here\n\n\
         def keep [a b: Type] (h: Same a b) (x: a): b := match h with\n  \
           | Here => x\n\n\
         def direct(): {IO} () := if carry natIsBool 7 then IO.print \"a\" else IO.print \"b\"\n\n\
         def shown(): {IO} () := IO.print \"${carry natIsBool 7}\"\n\n\
         def sound(): {IO} () := IO.print \"${keep natIsNat 4}\"\n",
    )
    .unwrap();
    let stopped = |what: &str, entry: &str, stderr: &str| {
        let hole = match entry.starts_with("Through") {
            true => "src/m.sw:3:34 (`natIsBool` isn't written yet)",
            false => "src/n.sw:6:37 (`natIsBool` isn't written yet)",
        };
        assert!(
            stderr.contains("reached `?` at ") && stderr.contains(hole),
            "{what}: {stderr}"
        );
    };
    let runs = [("Through.sound", "4\n"), ("Matched.sound", "4\n")];
    let stops = [
        "Through.viaDef",
        "Through.viaTheorem",
        "Through.shown",
        "Matched.direct",
        "Matched.shown",
    ];
    let mut runners: Vec<Vec<&str>> = vec![vec![], vec!["--reference"]];
    if Command::new("node").arg("--version").output().is_ok() {
        runners.push(vec!["--js"]);
    }
    for runner in runners {
        let run = |name: &str| {
            let mut args = vec!["run"];
            args.extend(&runner);
            args.push(name);
            stitchwort(&dir, &args)
        };
        for (entry, expected) in runs {
            let out = run(entry);
            let stderr = text(&out.stderr);
            assert_eq!(out.status.code(), Some(0), "{runner:?} {entry}: {stderr}");
            assert_eq!(text(&out.stdout), expected, "{runner:?} {entry}: {stderr}");
        }
        for entry in stops {
            let out = run(entry);
            let stderr = text(&out.stderr);
            assert_eq!(out.status.code(), Some(1), "{runner:?} {entry}: {stderr}");
            assert_eq!(text(&out.stdout), "", "{runner:?} {entry}: {stderr}");
            stopped(&format!("{runner:?} {entry}"), entry, &stderr);
        }
    }
    if Command::new("cc").arg("--version").output().is_ok() {
        let all = (runs.iter().map(|(e, out)| (*e, Some(*out)))).chain(stops.map(|e| (e, None)));
        for (entry, expected) in all {
            let exe = dir.join(format!("built-{entry}"));
            let built = stitchwort(&dir, &["build", entry, "-o", exe.to_str().unwrap()]);
            assert!(built.status.success(), "{entry}: {}", text(&built.stderr));
            let ran = Command::new(&exe).output().expect("run the executable");
            let (stdout, stderr) = (text(&ran.stdout), text(&ran.stderr));
            assert_eq!(
                ran.status.success(),
                expected.is_some(),
                "{entry}: {stdout}{stderr}"
            );
            match expected {
                Some(out) => assert_eq!(stdout, out, "{entry}"),
                None => {
                    assert_eq!(stdout, "", "{entry}: {stderr}");
                    stopped(entry, entry, &stderr);
                }
            }
        }
    }
}

/// A `?` the program never uses stops none of its casts (SW-5715): with an
/// unused false theorem in the file, a cast along a field matched out of a
/// record, one along a proved lemma that matches on the record, and a
/// `match` on an indexed proof taken from a constructor all run, as does
/// `examples/accept/quot-protomap.sw` (a cast along a lemma that reads a
/// proof field). So does a cast in a program that relies on another `?`,
/// when only code the program never runs passes its function a hole.
#[test]
fn a_hole_the_program_never_uses_stops_no_cast() {
    let dir = project("run-cast-unused", "sources: [src]\n");
    std::fs::write(
        dir.join("src/m.sw"),
        "namespace Unused\n\n\
         theorem unrelated: 1 + 1 = 3 := ?\n\n\
         type Box = | MkBox (n: Nat) (h: n = n)\n\n\
         theorem proofOf ∀ (b: Box): Nat = Nat := match b with\n  \
           | MkBox n h => byComputing\n\n\
         def direct (b: Box) (k: Nat): Nat := match b with\n  \
           | MkBox n h => J (t p => Nat) k h\n\n\
         def through (b: Box) (k: Nat): Nat := J (t p => t) k (proofOf b)\n\n\
         type Same (a: Type): Type → Prop =\n  \
           | Here: Same a a\n\n\
         type SBox = | MkSBox (h: Same Nat Nat)\n\n\
         def carry [a b: Type] (h: Same a b) (x: a): b := match h with\n  \
           | Here => x\n\n\
         def unboxS (b: SBox) (n: Nat): Nat := match b with\n  \
           | MkSBox h => carry h n\n\n\
         theorem sameHole: Same Nat Bool := ?\n\n\
         def neverRun (n: Nat): Bool := carry sameHole n\n\n\
         theorem sameNat: Same Nat Nat := Here\n\n\
         theorem other: 2 + 2 = 5 := ?\n\n\
         def ignoring (h: 2 + 2 = 5) (n: Nat): Nat := n\n\n\
         def viaField(): {IO} () := IO.print \"${direct (MkBox 1 byComputing) 4}\"\n\n\
         def viaLemma(): {IO} () := IO.print \"${through (MkBox 1 byComputing) 4}\"\n\n\
         def viaMatch(): {IO} () := IO.print \"${unboxS (MkSBox Here) 4}\"\n\n\
         def besideAnother(): {IO} () := IO.print \"${ignoring other (carry sameNat 4)}\"\n",
    )
    .unwrap();
    let example =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples/accept/quot-protomap.sw");
    let mut example = std::fs::read_to_string(example).unwrap();
    example.push_str("\ntheorem unrelated: 1 + 1 = 3 := ?\n");
    std::fs::write(dir.join("q.sw"), example).unwrap();
    let runs = [
        ("Unused.viaField", "4\n"),
        ("Unused.viaLemma", "4\n"),
        ("Unused.viaMatch", "4\n"),
        ("Unused.besideAnother", "4\n"),
        ("q.sw", "True\nFalse\nTrue\nTrue\naBcd\n5\n42\nGreater\n0\n"),
    ];
    let mut runners: Vec<Vec<&str>> = vec![vec![], vec!["--reference"]];
    if Command::new("node").arg("--version").output().is_ok() {
        runners.push(vec!["--js"]);
    }
    for runner in runners {
        for (entry, expected) in runs {
            let mut args = vec!["run"];
            args.extend(&runner);
            args.push(entry);
            let out = stitchwort(&dir, &args);
            let stderr = text(&out.stderr);
            assert_eq!(out.status.code(), Some(0), "{runner:?} {entry}: {stderr}");
            assert_eq!(text(&out.stdout), expected, "{runner:?} {entry}: {stderr}");
        }
    }
    if Command::new("cc").arg("--version").output().is_ok() {
        for (entry, expected) in runs.iter().filter(|(entry, _)| *entry != "q.sw") {
            let exe = dir.join(format!("built-{entry}"));
            let built = stitchwort(&dir, &["build", entry, "-o", exe.to_str().unwrap()]);
            assert!(built.status.success(), "{entry}: {}", text(&built.stderr));
            let ran = Command::new(&exe).output().expect("run the executable");
            let (stdout, stderr) = (text(&ran.stdout), text(&ran.stderr));
            assert!(ran.status.success(), "{entry}: {stdout}{stderr}");
            assert_eq!(stdout, *expected, "{entry}");
        }
    }
}

/// A test that only mentions a theorem with an open goal, which is erased
/// when the test runs, isn't affected.
#[test]
fn a_test_that_mentions_an_unfinished_theorem_still_runs() {
    let dir = project("test-theorem", "check:\n  open-goals: warn\n");
    std::fs::write(
        dir.join("src/t.sw"),
        "namespace Book\n\n\
         def next (n: Nat) (h: 0 + n = n): Nat := n + 1\n\n\
         test \"uses a proof\" := next 1 (exercise 1) == 2\n",
    )
    .unwrap();
    let out = stitchwort(&dir, &["test"]);
    let stdout = text(&out.stdout);
    assert_eq!(out.status.code(), Some(0), "{stdout}{}", text(&out.stderr));
    assert!(
        stdout.contains("✓ uses a proof  ran  (assuming `exercise`)"),
        "{stdout}"
    );
}

/// A passing test that relies on several unfinished proofs names each it
/// assumes, the first three and then how many more; `--json` lists them all
/// (SW-2939).
#[test]
fn a_passing_test_lists_every_open_goal_it_assumes() {
    let dir = project("test-assuming", "check:\n  open-goals: warn\n");
    std::fs::write(
        dir.join("src/t.sw"),
        "namespace Book\n\n\
         theorem g1 (n: Nat): n = n := ?\n\n\
         theorem g2 (n: Nat): n = n := ?\n\n\
         theorem g3 (n: Nat): n = n := ?\n\n\
         theorem g4 (n: Nat): n = n := ?\n\n\
         def pick (n: Nat) (h1: n = n) (h2: n = n) (h3: n = n) (h4: n = n): Nat := n\n\n\
         test \"uses four\" := pick 0 (g1 0) (g2 0) (g3 0) (g4 0) == 0\n",
    )
    .unwrap();
    let out = stitchwort(&dir, &["test"]);
    let json = stitchwort(&dir, &["test", "--json"]);
    let stdout = text(&out.stdout);
    assert_eq!(out.status.code(), Some(0), "{stdout}{}", text(&out.stderr));
    assert!(
        stdout.contains("✓ uses four  ran  (assuming `g1`, `g2`, `g3`, and 1 more)"),
        "{stdout}"
    );
    let json = text(&json.stdout);
    let v: serde_json::Value = serde_json::from_str(&json).expect(&json);
    let assuming = v["tests"][0]["assuming"].as_array().expect(&json);
    let named: Vec<(&str, &str)> = (assuming.iter())
        .map(|a| {
            let declaration = a["declaration"].as_str().expect(&json);
            let short = declaration.rsplit('.').next().unwrap();
            (short, a["kind"].as_str().unwrap())
        })
        .collect();
    assert_eq!(
        named,
        [
            ("g1", "goal"),
            ("g2", "goal"),
            ("g3", "goal"),
            ("g4", "goal")
        ],
        "{json}"
    );
    assert_eq!(assuming[0]["line"], 3, "{json}");
}

fn json_status(json: &str) -> Option<i32> {
    // `"ok":false` is what a nonzero exit says.
    json.contains(r#""ok":false"#).then_some(1)
}

#[test]
fn without_the_setting_a_test_that_reaches_an_open_goal_still_fails() {
    let dir = project("test-fail", "sources: [src]\n");
    std::fs::write(
        dir.join("src/t.sw"),
        "namespace Book\n\n\
         test \"one is one\" := 1 == 1\n\n\
         test \"two is two\" := two == 2\n",
    )
    .unwrap();
    let out = stitchwort(&dir, &["test"]);
    let stderr = text(&out.stderr);
    assert_eq!(out.status.code(), Some(1), "{stderr}");
    assert!(
        stderr.contains("2 goals open, reported as warnings"),
        "{stderr}"
    );
    assert!(
        text(&out.stdout).contains("✗ two is two"),
        "{}",
        text(&out.stdout)
    );
}

#[test]
fn a_bad_value_is_a_project_file_error() {
    let dir = project("bad", "check:\n  open-goals: maybe\n");
    let out = stitchwort(&dir, &["check"]);
    let stderr = text(&out.stderr);
    assert_eq!(out.status.code(), Some(1), "{stderr}");
    assert!(
        stderr.contains("`check: open-goals:` is `maybe`, which isn't a setting"),
        "{stderr}"
    );
    assert!(
        stderr.contains("the settings are `warn` (the default) and `error` (or `fail`)"),
        "{stderr}"
    );
}

#[test]
fn an_unknown_key_under_check_names_the_known_one() {
    let dir = project("key", "check:\n  open-goal: warn\n");
    let out = stitchwort(&dir, &["check"]);
    let stderr = text(&out.stderr);
    assert_eq!(out.status.code(), Some(1), "{stderr}");
    assert!(
        stderr.contains("the known key under `check:` is `open-goals`"),
        "{stderr}"
    );
}

/// What uses an open goal is checked by the kernel assuming the goal holds
/// (docs/proposals/using-unfinished-proofs.md, SW-2805): a proof that goes
/// round in circles is an error now, not when the goal is filled. What
/// relies on a goal is still unfinished: `audit` fails it, and a use that
/// has to compute through a `?` is unfinished rather than an error.
#[test]
fn users_of_an_open_goal_are_checked_and_stay_unfinished() {
    let dir = project("users", "check:\n  open-goals: warn\n");
    std::fs::write(
        dir.join("src/u.sw"),
        "namespace Book\n\n\
         theorem uses (n: Nat): 0 + n = n := exercise n\n\n\
         theorem twoIsTwo: two = two := byComputing\n\n\
         theorem twoIsThree: two = 3 := byComputing\n",
    )
    .unwrap();
    let out = stitchwort(&dir, &["check"]);
    let stderr = text(&out.stderr);
    assert_eq!(out.status.code(), Some(0), "{stderr}");
    let audit = stitchwort(&dir, &["audit", "--no-search"]);
    let stdout = text(&audit.stdout);
    assert_eq!(audit.status.code(), Some(1), "{stdout}");
    for name in ["Book.uses", "Book.twoIsTwo"] {
        assert!(
            stdout.contains(&format!("✗ {name}\n    fail: relies on an open goal: ")),
            "{stdout}"
        );
    }
    assert!(
        stdout.contains("✗ Book.twoIsThree\n    fail: can't be checked until `two`'s goal ("),
        "{stdout}"
    );
    // `check` says which are checked assuming goals hold and which aren't
    // checked at all.
    assert!(
        stderr.contains("declarations rely on open goals, checked assuming they hold"),
        "{stderr}"
    );
    assert!(
        stderr.contains("1 declaration can't be checked until a goal is filled"),
        "{stderr}"
    );
    assert!(
        stderr.contains("Book.twoIsThree  needs `two`'s goal ("),
        "{stderr}"
    );
    std::fs::write(
        dir.join("src/u.sw"),
        "namespace Book\n\n\
         theorem circular (n: Nat): 0 + n = n := let _ := exercise n; circular n\n",
    )
    .unwrap();
    let out = stitchwort(&dir, &["check"]);
    let stderr = text(&out.stderr);
    assert_eq!(out.status.code(), Some(1), "{stderr}");
    assert!(
        stderr.contains("can't show that `Book.circular` terminates"),
        "{stderr}"
    );
}

/// A test that relies on a gap runs on the reference evaluator, many times
/// slower than native code. Where it takes long the output says so and why, and
/// not for the one that is quick (SW-9459).
#[test]
fn a_test_slowed_down_by_a_wrong_lemma_says_why() {
    let dir = project("slow", "check:\n  open-goals: warn\n");
    std::fs::write(
        dir.join("src/s.sw"),
        "namespace Slow\n\n\
         theorem smaller (n: Nat): n / 2 < n := arithmetic\n\n\
         def count (n found: Nat): Nat\n    decreasing n\n:=\n  match n with\n    \
         | 0 => found\n    \
         | Succ m => count (Succ m / 2) (found + 1) [decreasing := smaller (Succ m)]\n\n\
         def work (rounds: Nat): Nat := (0 ..< rounds).foldLeft 0 (sum n => sum + count n 0)\n\n\
         test \"quick\" := count 8 0 == 4\n\n\
         test \"long\" := work 40000 > 0\n",
    )
    .unwrap();
    let out = stitchwort(&dir, &["test", "Slow"]);
    let stdout = text(&out.stdout);
    let note = stdout.lines().find(|l| l.starts_with("note: "));
    let note = note.unwrap_or_else(|| panic!("{stdout}{}", text(&out.stderr)));
    assert!(
        note.starts_with("note: \"long\" ran on the slow evaluator")
            && note.contains("it relies on `smaller`, which has an error (")
            && note.contains("src/s.sw:3:"),
        "{note}"
    );
}

/// `check --counterexamples` on a false statement left as `?`: it is
/// checked only assuming its goal holds, so a counterexample says the goal
/// is false, not that the checker is wrong (SW-2837).
#[test]
fn a_counterexample_to_an_assumed_goal_is_not_a_checked_theorem() {
    let dir = project("counterexample", "check:\n  open-goals: warn\n");
    std::fs::write(
        dir.join("src/w.sw"),
        "namespace Book\n\ntheorem wrong (n: Nat): n + 1 = n := ?\n",
    )
    .unwrap();
    let out = stitchwort(&dir, &["check", "--counterexamples"]);
    let stdout = text(&out.stdout);
    assert!(stdout.contains("✗ Book.wrong"), "{stdout}");
    assert!(!stdout.contains("this theorem checked"), "{stdout}");
}

/// A use of a definition whose only `?` is in a proof argument computes as
/// usual, so a mistake in it is reported; one that is stuck on a goal can't
/// be decided until the goal is filled, from this namespace or another
/// (SW-2837).
#[test]
fn only_a_use_stuck_on_a_goal_waits_for_it() {
    let dir = project("stuck", "check:\n  open-goals: warn\n");
    let double = "namespace Book\n\n\
                  def keep (n: Nat) (h: n = n): Nat := n\n\n\
                  def double (n: Nat): Nat := keep (n + n) ?\n";
    let check = |book: &str, other: &str| {
        std::fs::write(dir.join("src/d.sw"), book).unwrap();
        std::fs::write(
            dir.join("src/o.sw"),
            format!("namespace Other\n\n{other}\n"),
        )
        .unwrap();
        let out = stitchwort(&dir, &["check"]);
        (out.status.code(), text(&out.stderr))
    };
    let (code, stderr) = check(double, "theorem twoIsThree: Book.two = 3 := byComputing");
    assert_eq!(code, Some(0), "{stderr}");
    let wrong = format!("{double}\ntheorem doubleWrong: double 2 = 5 := byComputing\n");
    let (code, stderr) = check(&wrong, "");
    assert_eq!(code, Some(1), "{stderr}");
    assert!(
        stderr.contains("`double 2` and `5` aren't equal"),
        "{stderr}"
    );
    let (code, stderr) = check(
        double,
        "theorem doubleWrong: Book.double 2 = 5 := byComputing",
    );
    assert_eq!(code, Some(1), "{stderr}");
    assert!(
        stderr.contains("`Book.double 2` and `5` aren't equal"),
        "{stderr}"
    );
}

/// `goal` without `--at` lists every open goal, what relies on it and what
/// waits for it (D3505), and `axioms` names the goals instead of refusing.
#[test]
fn goal_lists_every_open_goal_with_what_relies_on_it() {
    let dir = project("goal-list", "check:\n  open-goals: warn\n");
    std::fs::write(
        dir.join("src/u.sw"),
        "namespace Book\n\n\
         theorem uses (n: Nat): 0 + n = n := exercise n\n\n\
         theorem twoIsThree: two = 3 := byComputing\n",
    )
    .unwrap();
    let out = stitchwort(&dir, &["goal"]);
    let stdout = text(&out.stdout);
    assert_eq!(out.status.code(), Some(0), "{stdout}{}", text(&out.stderr));
    assert!(stdout.starts_with("2 goals open\n"), "{stdout}");
    assert!(stdout.contains("`Book.exercise`  "), "{stdout}");
    assert!(
        stdout.contains("  ⊢ 0 + n = n\n    computes to n = n\n  relied on by: Book.uses\n"),
        "{stdout}"
    );
    assert!(
        stdout.contains("can't be checked until it is filled: Book.twoIsThree"),
        "{stdout}"
    );
    let json = stitchwort(&dir, &["goal", "--json"]);
    let json: serde_json::Value = serde_json::from_slice(&json.stdout).expect("one JSON object");
    assert_eq!(json["open"], 2);
    let goals = json["goals"].as_array().unwrap();
    let exercise = goals
        .iter()
        .find(|g| g["declaration"] == "Book.exercise")
        .unwrap();
    assert_eq!(exercise["reliedOnBy"], serde_json::json!(["Book.uses"]));
    assert_eq!(exercise["blocking"], serde_json::json!([]));
    let axioms = stitchwort(&dir, &["axioms", "Book.uses"]);
    let stdout = text(&axioms.stdout);
    assert_eq!(axioms.status.code(), Some(0), "{stdout}");
    assert!(
        stdout.contains("open goal in `Book.exercise` ("),
        "{stdout}"
    );
}

/// `goal NAMESPACE` checks only that namespace and what it uses, and lists
/// the open goals in it (SW-4136): not the other namespaces' goals.
#[test]
fn goal_with_a_namespace_lists_only_its_open_goals() {
    let dir = project("goal-ns", "check:\n  open-goals: warn\n");
    std::fs::write(
        dir.join("src/z.sw"),
        "namespace Other\n\ntheorem later (n: Nat): n * 1 = n := ?\n",
    )
    .unwrap();
    let out = stitchwort(&dir, &["goal", "Other"]);
    let stdout = text(&out.stdout);
    assert_eq!(out.status.code(), Some(0), "{stdout}{}", text(&out.stderr));
    assert!(stdout.starts_with("1 goal open\n"), "{stdout}");
    assert!(stdout.contains("`Other.later`  "), "{stdout}");
    assert!(!stdout.contains("Book."), "{stdout}");
    let json = stitchwort(&dir, &["goal", "Book", "--json"]);
    let json: serde_json::Value = serde_json::from_slice(&json.stdout).expect("one JSON object");
    assert_eq!(json["open"], 2);
    assert!(
        (json["goals"].as_array().unwrap().iter()).all(|g| {
            g["declaration"]
                .as_str()
                .is_some_and(|d| d.starts_with("Book."))
        }),
        "{json}"
    );
}

/// `goal --summary` counts the open goals per namespace, in the project's
/// order, saying which are done, and the total: a reader working through a
/// book sees their progress chapter by chapter (SW-2897, book gap G6).
#[test]
fn goal_summary_counts_each_namespace_and_lists_the_done_ones() {
    let dir = project("goal-summary", "check:\n  open-goals: warn\n");
    std::fs::write(
        dir.join("src/z.sw"),
        "namespace Other\n\ntheorem quiet (n: Nat): n + 0 = n := arithmetic\n",
    )
    .unwrap();
    let out = stitchwort(&dir, &["goal", "--summary"]);
    let stdout = text(&out.stdout);
    assert_eq!(out.status.code(), Some(0), "{stdout}{}", text(&out.stderr));
    assert_eq!(
        stdout,
        "Book: 2 open\nOther: done\n2 goals open in 1 of 2 namespaces\n"
    );
    let json = stitchwort(&dir, &["goal", "--summary", "--json"]);
    assert_eq!(json.status.code(), Some(0), "{}", text(&json.stderr));
    let json: serde_json::Value = serde_json::from_slice(&json.stdout).expect("one JSON object");
    assert_eq!(json["open"], 2);
    assert_eq!(
        json["namespaces"],
        serde_json::json!([
            {"name": "Book", "open": 2},
            {"name": "Other", "open": 0},
        ])
    );
}

/// A goal that mentions an earlier `?` shows it as `?`, not as the name of
/// the assumption made for it (SW-2837, N3); a `decreasing` obligation and
/// a test are named by the declaration the reader wrote (N4, N5).
#[test]
fn goals_show_earlier_holes_as_question_marks_and_owners_as_written() {
    let dir = project("names", "check:\n  open-goals: warn\n");
    std::fs::write(
        dir.join("src/n.sw"),
        "namespace Book\n\n\
         def pick (n: Nat): Nat :=\n  let x: Nat := ?\n  let y: Nat := x + n\n  ?\n\n\
         def gcd2 (a: Nat) (b: Nat): Nat\n    decreasing b\n:=\n  \
         if h: b = 0 then a else gcd2 b (a % b) [decreasing := ?]\n\n\
         test \"never\" := ?\n",
    )
    .unwrap();
    let out = stitchwort(&dir, &["goal", "--json"]);
    let shown = stitchwort(&dir, &["check"]);
    let stderr = text(&shown.stderr);
    assert!(stderr.contains("x: Nat := ?\n"), "{stderr}");
    assert!(stderr.contains("y: Nat := ? + n"), "{stderr}");
    let json: serde_json::Value = serde_json::from_slice(&out.stdout).expect("one JSON object");
    let names: Vec<&str> = json["goals"]
        .as_array()
        .unwrap()
        .iter()
        .map(|g| g["declaration"].as_str().unwrap())
        .collect();
    assert!(names.contains(&"Book.gcd2"), "{names:?}");
    assert!(names.contains(&"Book.test \"never\""), "{names:?}");
}

/// A use of a declaration that waits for a goal waits for the same goal,
/// down a chain of uses and across namespaces, and is named with it; one
/// whose signature waited, so has no definition, too. A real error beside
/// such a use is still reported (SW-2855).
#[test]
fn a_use_of_what_waits_for_a_goal_waits_for_it_too() {
    let dir = project("transitive", "check:\n  open-goals: warn\n");
    std::fs::write(
        dir.join("src/h.sw"),
        "namespace Book\n\n\
         def half: Nat -> Nat\n  | Zero => 0\n  | Succ k => ?\n\n\
         theorem halfOne: half 1 = 0 := byComputing\n\n\
         theorem usesHalfOne: halfOne = halfOne := byComputing\n\n\
         theorem usesUses: usesHalfOne = usesHalfOne := byComputing\n\n\
         theorem sigWaits: (byComputing: half 1 = 0) = byComputing := byComputing\n",
    )
    .unwrap();
    std::fs::write(
        dir.join("src/o.sw"),
        "namespace Other\n\n\
         theorem otherUses: Book.usesHalfOne = Book.usesHalfOne := byComputing\n\n\
         theorem otherSig: Book.sigWaits = Book.sigWaits := byComputing\n",
    )
    .unwrap();
    let out = stitchwort(&dir, &["check"]);
    let stderr = text(&out.stderr);
    assert_eq!(out.status.code(), Some(0), "{stderr}");
    assert!(!stderr.contains("E-FAILED-DEPENDENCY"), "{stderr}");
    for name in [
        "Book.halfOne ",
        "Book.usesHalfOne ",
        "Book.usesUses ",
        "Book.sigWaits ",
        "Other.otherUses ",
        "Other.otherSig ",
    ] {
        let line = stderr.lines().find(|l| l.trim_start().starts_with(name));
        assert!(
            line.is_some_and(|l| l.contains("needs `half`'s goal")),
            "{name}: {stderr}"
        );
    }
    let goal = text(&stitchwort(&dir, &["goal"]).stdout);
    assert!(
        goal.contains("Book.usesUses") && goal.contains("Other.otherSig"),
        "{goal}"
    );
    let audit = text(&stitchwort(&dir, &["audit"]).stdout);
    assert!(
        audit.contains("✗ Other.otherUses\n    fail: can't be checked until `half`'s goal"),
        "{audit}"
    );
    std::fs::write(
        dir.join("src/b.sw"),
        "namespace Book\n\ntheorem bad (h: halfOne = halfOne): 1 = 2 := byComputing\n",
    )
    .unwrap();
    let out = stitchwort(&dir, &["check"]);
    let stderr = text(&out.stderr);
    assert_eq!(out.status.code(), Some(1), "{stderr}");
    assert!(stderr.contains("`1` and `2` aren't equal"), "{stderr}");
}

/// A project whose `Book.slot` and ability `Book.Ask` have signatures that
/// wait for `width`'s goal.
fn waiting_signatures(name: &str) -> TempFolder {
    let dir = project(name, "check:\n  open-goals: warn\n");
    std::fs::write(
        dir.join("src/w.sw"),
        "namespace Book\n\n\
         def width: Nat -> Type\n  | 0 => Nat\n  | Succ n => ?\n\n\
         def half: Nat -> Nat\n  | 0 => 0\n  | Succ n => ?\n\n\
         theorem halfOne: half 1 = 0 := byComputing\n\n\
         theorem slot (x: width 1) (y: Nat) (h: x = y): 1 = 1 := byComputing\n\n\
         def sized (x: width 1) (y: Nat) (h: x = y): Nat := y\n\n\
         ability Ask where\n  ask: (slot = slot) -> {Ask} Nat\n\n\
         type Holder = | Hold (h: slot = slot)\n",
    )
    .unwrap();
    dir
}

/// A theorem whose signature waits for a goal, so that it has no
/// definition, gets a verdict from `audit`, also when it is named; a `def`
/// gets none, as ever.
#[test]
fn audit_tells_of_a_theorem_whose_signature_waits_for_a_goal() {
    let dir = waiting_signatures("audit-signature");
    for args in [&["audit"][..], &["audit", "Book.slot"]] {
        let out = stitchwort(&dir, args);
        let (stdout, stderr) = (text(&out.stdout), text(&out.stderr));
        assert_eq!(out.status.code(), Some(1), "{stdout}{stderr}");
        let verdict = (stdout.lines())
            .skip_while(|l| !l.ends_with(" Book.slot"))
            .nth(1);
        assert!(
            verdict.is_some_and(|l| l.contains("fail: can't be checked until `width`'s goal")),
            "{args:?}: {stdout}{stderr}"
        );
        assert!(!stdout.contains("Book.sized"), "{stdout}");
    }
}

/// A use of a type, an ability or an operation of another namespace that
/// waits for a goal waits for it too: in a signature, in a row, in a
/// handler's clause and in a clause of `match reify`.
#[test]
fn a_use_of_a_type_or_an_ability_that_waits_for_a_goal_waits_for_it_too() {
    let dir = waiting_signatures("ability");
    std::fs::write(
        dir.join("src/o.sw"),
        "namespace Other\n\n\
         ability Tell where\n  tell: Nat -> {Tell} Nat\n\n\
         def tells (u: ()): {Tell} Nat := tell 1\n\n\
         def asks (u: ()): {Book.Ask} Nat := 3\n\n\
         def holds (x: Book.Holder): Nat := 3\n\n\
         def handled: Nat := handle 3 with\n  | return x => x\n  | Book.Ask.ask h, k => k 3\n\n\
         theorem reified: 1 = 1 := match reify (() => tells ()) with\n  \
         | return x => byComputing\n  | Book.Ask.ask h, k => byComputing\n",
    )
    .unwrap();
    let out = stitchwort(&dir, &["check"]);
    let stderr = text(&out.stderr);
    assert_eq!(out.status.code(), Some(0), "{stderr}");
    for name in [
        "Other.asks ",
        "Other.handled ",
        "Other.reified ",
        "Book.Ask.ask ",
    ] {
        let line = stderr.lines().find(|l| l.trim_start().starts_with(name));
        assert!(
            line.is_some_and(|l| l.contains("needs `width`'s goal")),
            "{name}: {stderr}"
        );
    }
    assert!(!stderr.contains('%'), "{stderr}");
}

/// `eval` of what waits for a goal, or relies on one that stands for a
/// proof, names the goal, as `run` does (SW-2858).
#[test]
fn eval_of_something_unfinished_names_the_goal() {
    let dir = waiting_signatures("eval");
    for (expression, goal) in [
        ("halfOne", Some("`half`'s goal (")),
        ("sized 1 1", Some("`width`'s goal (")),
        ("exercise 1", Some("`exercise`'s goal (")),
        // Its own `?` is where the message points.
        ("1 + ?", None),
    ] {
        let out = stitchwort(&dir, &["eval", "src/w.sw", expression]);
        let stderr = text(&out.stderr);
        assert_eq!(out.status.code(), Some(1), "{stderr}");
        assert!(stderr.contains("[E-UNFINISHED]"), "{stderr}");
        match goal {
            Some(goal) => assert!(
                stderr.contains(&format!("Note: it waits until {goal}")),
                "{stderr}"
            ),
            None => assert!(!stderr.contains("it waits until"), "{stderr}"),
        }
    }
}

/// A declaration with two messages, each showing a term stuck on a
/// different goal, waits for both (SW-2856).
#[test]
fn a_use_stuck_on_goals_in_several_messages_waits_for_all_of_them() {
    let dir = project("several", "check:\n  open-goals: warn\n");
    std::fs::write(
        dir.join("src/s.sw"),
        "namespace Book\n\n\
         def a: Nat -> Nat\n  | Zero => 0\n  | Succ k => ?\n\n\
         def b: Nat -> Nat\n  | Zero => 0\n  | Succ k => ?\n\n\
         def pick: Nat -> Bool\n\
         \x20 | Zero => (byComputing: a 1 = 5) = byComputing\n\
         \x20 | Succ k => (byComputing: b 1 = 5) = byComputing\n",
    )
    .unwrap();
    let out = stitchwort(&dir, &["check"]);
    let stderr = text(&out.stderr);
    assert_eq!(out.status.code(), Some(0), "{stderr}");
    let line = stderr
        .lines()
        .find(|l| l.trim_start().starts_with("Book.pick "));
    assert!(
        line.is_some_and(|l| l.contains("`a`'s goal") && l.contains("`b`'s goal")),
        "{stderr}"
    );
}

/// What the compiler made for a written declaration isn't a theorem the
/// reader wrote: not `gcd2.unfold`, nor a recursive type's `induct` (found
/// by its span, which is its type's), SW-2856.
#[test]
fn what_the_compiler_made_is_not_counted_as_written() {
    let dir = project("generated", "check:\n  open-goals: warn\n");
    std::fs::write(
        dir.join("src/g.sw"),
        "namespace Book\n\n\
         def half (n: Nat): Nat := ?\n\n\
         def gcd2 (a b: Nat): Nat\n    decreasing b\n:=\n\
         \x20 let r := a % b\n\
         \x20 if r < b then (if b = 0 then half a else gcd2 b r) else a\n\n\
         theorem viaUnfold (a b: Nat): gcd2 a b = gcd2 a b := rewrite gcd2.unfold a b then byComputing\n\n\
         type Rose = | Node (xs: List Rose) (n: Std.Vec Nat (half 2))\n",
    )
    .unwrap();
    let goal = text(&stitchwort(&dir, &["goal"]).stdout);
    let line = goal
        .lines()
        .find(|l| l.contains("relied on by:"))
        .unwrap_or_else(|| panic!("{goal}"));
    assert_eq!(
        line.trim(),
        "relied on by: Book.gcd2, Book.viaUnfold",
        "{goal}"
    );
}

/// A goal whose statement steps at once, many times (`countDown 100000 []`),
/// is stated as written, without computing it: it becomes an assumption the
/// next theorem relies on, rather than running out or falling back (SW-2843).
#[test]
fn a_goal_that_would_compute_deeply_is_assumed_as_written() {
    let dir = project("deep", "check:\n  open-goals: warn\n");
    std::fs::write(
        dir.join("src/a.sw"),
        "namespace Book\n\n\
         def countDown (n: Nat) (acc: List Nat): List Nat := match n with\n  \
         | Zero => acc\n  \
         | Succ k => countDown k [k, ..acc]\n\n\
         theorem opening: countDown 100000 [] = [] := ?\n\n\
         theorem user: countDown 100000 [] = [] := opening\n",
    )
    .unwrap();
    let out = stitchwort(&dir, &["check"]);
    let stderr = text(&out.stderr);
    assert_eq!(out.status.code(), Some(0), "{stderr}");
    assert!(!stderr.contains("E-RESOURCE"), "{stderr}");
    assert!(
        stderr.contains("1 declaration relies on open goals"),
        "{stderr}"
    );
}

/// A function given by its name where a wider row is expected is shown by
/// that name, in a goal and in a type mismatch, and no `computes to` line
/// says it again as `x => c x`. A lambda somebody wrote stays one (SW-7938).
#[test]
fn a_function_passed_by_name_is_shown_by_its_name() {
    let dir = TempFolder::new("stitchwort-goals-by-name");
    std::fs::write(
        dir.join("a.sw"),
        "import Std (Nat, State)\n\n\
         def ran (start: Nat) (prog: () → {State Nat | e} Nat): {e} Nat := (State.run start prog).snd\n\n\
         theorem open ∀ (c: () → {State Nat} Nat) (h: ran 1 c = 5): ran 2 c = 5 := ?\n\n\
         theorem wrong ∀ (c: () → {State Nat} Nat) (h: ran 1 c = 5): ran 2 c = 5 := h\n\n\
         theorem written ∀ (xs: List Nat) (f: Nat → Nat): xs.map (x => f x) = [] := ?\n",
    )
    .unwrap();
    let stderr = text(&stitchwort(&dir, &["check", "a.sw"]).stderr);
    for shown in [
        "h: ran 1 c = 5",
        "⊢ ran 2 c = 5",
        "expected `ran 2 c = 5`, but this has type `ran 1 c = 5`",
        "⊢ xs.map (x => f x) = []",
    ] {
        assert!(stderr.contains(shown), "{shown}: {stderr}");
    }
    assert!(!stderr.contains("=> c "), "{stderr}");
    assert!(!stderr.contains("computes to"), "{stderr}");
}
