//! `check` that stops before finishing says so and exits 3 (SW-4032): a
//! resource limit or a signal from outside (an outer `timeout`, or Ctrl-C).
//! An internal budget that gives up is an ordinary error, in a check that
//! finished, and still exits 1.

use std::path::Path;
use std::process::{Command, Output, Stdio};
use std::time::Duration;

use crate::library::{FRESH, Fresh as _, RunCache};
use crate::temp_folder::TempFolder;
use crate::temp_path::TempPath;

/// A project folder named `proj` in a fresh temporary folder for `test`.
fn project(test: &str, files: &[(&str, &str)]) -> TempPath {
    let base = TempFolder::new(&format!("stitchwort-early-{test}"));
    let dir = base.join("proj");
    for (path, text) in files {
        let full = dir.join(path);
        std::fs::create_dir_all(full.parent().unwrap()).unwrap();
        std::fs::write(full, text).unwrap();
    }
    TempPath::new(base, dir)
}

fn stitchwort(cwd: &Path, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_stitchwort"))
        .args(args)
        .current_dir(cwd)
        .fresh_output()
}

fn text(bytes: &[u8]) -> String {
    String::from_utf8_lossy(bytes).to_string()
}

/// An internal budget that gave up is an error in a check that finished:
/// `rewrite repeatedly` made its 500 rewrites, so the proof failed, but the
/// check itself completed.
const BUDGET: &str = "import Std (Nat)\n\n\
                      theorem bad ∀ (a b: Nat) (there: a = b) (back: b = a): a + 1 = b + 1 :=\n\
                      \x20 rewrite repeatedly [there, back]\n";

#[test]
fn a_budget_error_exits_one_without_an_early_stop_line() {
    let dir = project("budget", &[("budget.sw", BUDGET)]);
    let out = stitchwort(&dir, &["check", FRESH, "budget.sw"]);
    let stderr = text(&out.stderr);
    assert_eq!(out.status.code(), Some(1), "{stderr}");
    assert!(
        stderr.contains("E-REWRITE-REPEATEDLY-BUDGET"),
        "the budget isn't named:\n{stderr}"
    );
    assert!(
        !stderr.contains("check stopped early:"),
        "a budget error isn't a check that stopped early:\n{stderr}"
    );
}

/// A value too large to write out in `big`, then a false theorem.
const TOO_LARGE: &str = "import Std (Eq, Nat)\n\n\
                         type Tree =\n  | Leaf (n: Nat)\n  | Node (left: Tree) (right: Tree)\n\n\
                         def grow: Nat → Tree → Tree\n  | Zero, tree => tree\n  \
                         | Succ n, tree => grow n (Node tree tree)\n\n\
                         theorem big (x: Nat) (t: Tree) (same: t = grow 30 (Leaf x)) \
                         (p: Tree → Prop) (h: p t): p (grow 30 (Leaf x)) :=\n\
                         \x20 rewrite same then h\n\n\
                         theorem wrong: 1 = 2 := byComputing\n";

/// A value too large to write out uses no limit up: the rest of the file is
/// checked, so the check finished (SW-8714).
#[test]
fn a_value_too_large_to_write_out_does_not_stop_the_check() {
    let dir = project("too-large", &[("large.sw", TOO_LARGE)]);
    let out = stitchwort(&dir, &["check", FRESH, "large.sw"]);
    let stderr = text(&out.stderr);
    assert_eq!(out.status.code(), Some(1), "{stderr}");
    for line in ["too large to write out", "2 errors: in `big` and `wrong`"] {
        assert!(stderr.contains(line), "no `{line}` in:\n{stderr}");
    }
    assert!(!stderr.contains("check stopped early:"), "{stderr}");
}

/// A resource limit stopped the check, and the line says which declaration
/// it was checking.
const RESOURCE: &str = include_str!("../../../../examples/reject/resource-steps-unfolding.sw");

#[test]
fn a_check_stopped_by_a_resource_limit_says_where_and_exits_three() {
    let dir = project("resource", &[("resource.sw", RESOURCE)]);
    let out = stitchwort(&dir, &["check", FRESH, "resource.sw"]);
    let stderr = text(&out.stderr);
    assert_eq!(out.status.code(), Some(3), "{stderr}");
    assert!(
        stderr.contains("check stopped early: ran out of resources"),
        "no line saying it ran out:\n{stderr}"
    );
    assert!(
        stderr.contains("while checking `"),
        "the declaration isn't named:\n{stderr}"
    );
}

/// A check that takes long enough to signal: three billion steps of a loop,
/// minutes even in a release build.
const SLOW: &str = "import Std (Eq, Nat)\n\n\
                    def isEvenFrom: Nat → Bool → Bool\n  | Zero, sofar => sofar\n  \
                    | Succ n, True => isEvenFrom n False\n  | Succ n, False => isEvenFrom n True\n\n\
                    theorem evenBig: isEvenFrom 3000000000 True = True := byComputing\n";

#[cfg(unix)]
#[test]
fn a_signal_that_stops_a_check_says_so_and_exits_three() {
    use nix::sys::signal::{Signal, kill};
    use nix::unistd::Pid;

    let dir = project("signal", &[("slow.sw", SLOW)]);
    let cache = RunCache::new();
    let child = Command::new(env!("CARGO_BIN_EXE_stitchwort"))
        .args(["check", "slow.sw"])
        .args(cache.flags())
        .current_dir(&dir)
        .stdin(Stdio::null())
        .stdout(Stdio::null())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn stitchwort");
    // Its handler is installed before it starts checking; this is still
    // long before the check would finish.
    std::thread::sleep(Duration::from_secs(1));
    kill(Pid::from_raw(child.id() as i32), Signal::SIGTERM).expect("send SIGTERM");
    let out = child.wait_with_output().expect("wait for stitchwort");
    let stderr = text(&out.stderr);
    assert_eq!(out.status.code(), Some(3), "{stderr}");
    assert!(
        stderr.contains("check stopped early: stopped by SIGTERM"),
        "no line saying a signal stopped it:\n{stderr}"
    );
}

/// A declaration that computes for hours.
const FOREVER: &str = "def count: Nat → Nat → Nat\n  | Zero, sum => sum\n  \
                       | Succ n, sum => count n (sum + 1)\n\n\
                       theorem slow: count 2000000000 0 = 2000000000 := byComputing\n";

/// Runs `stitchwort ARGS` in the project `dir` with a [`RunCache`], stops it with `SIGTERM` at
/// the first note that `Second.slow` is taking long, and gives what it
/// printed on standard error; it must exit 3.
#[cfg(unix)]
fn stopped_in_second(dir: &Path, args: &[&str]) -> String {
    stopped_in_second_ignoring(None, dir, args)
}

/// [`stopped_in_second`] for a `stitchwort` started ignoring `ignored`,
/// which it is sent just before `SIGTERM`.
#[cfg(unix)]
fn stopped_in_second_ignoring(
    ignored: Option<nix::sys::signal::Signal>,
    dir: &Path,
    args: &[&str],
) -> String {
    use nix::sys::signal::{Signal, kill};
    use nix::unistd::Pid;
    use std::io::{BufRead, BufReader, Read};

    let cache = RunCache::new();
    let mut command = Command::new(env!("CARGO_BIN_EXE_stitchwort"));
    command
        .args(args)
        .args(cache.flags())
        .current_dir(dir)
        .stdin(Stdio::null())
        .stdout(Stdio::null())
        .stderr(Stdio::piped());
    crate::signals::ignoring(&mut command, ignored);
    let mut child = command.spawn().expect("spawn stitchwort");
    let mut stderr = BufReader::new(child.stderr.take().unwrap());
    let mut seen = String::new();
    while !seen.contains("still checking `Second.slow`") {
        let read = stderr.read_line(&mut seen).expect("read stderr");
        assert_ne!(read, 0, "the check ended by itself:\n{seen}");
    }
    let pid = Pid::from_raw(child.id() as i32);
    if let Some(ignored) = ignored {
        kill(pid, ignored).expect("send the ignored signal");
    }
    kill(pid, Signal::SIGTERM).expect("send SIGTERM");
    stderr.read_to_string(&mut seen).expect("read stderr");
    let status = child.wait().expect("wait for stitchwort");
    assert_eq!(status.code(), Some(3), "{seen}");
    seen
}

/// `nohup stitchwort check` (and `lint`, by the same code) carries on when
/// the terminal closes: what stops it is the `SIGTERM` that comes after the
/// `SIGHUP`. (SW-7543: on Linux, where an ignored signal can be waited for
/// while it is blocked, the `SIGHUP` did. macOS drops it, so this can't fail
/// there.)
#[cfg(unix)]
#[test]
fn a_check_ignoring_a_signal_carries_on() {
    use nix::sys::signal::Signal;
    let second = format!("namespace Second\n\nimport Std (Eq, Nat)\n\n{FOREVER}");
    let dir = project(
        "ignoring",
        &[
            ("stitchwort.yaml", "sources: [src]\n"),
            ("src/Second.sw", &second),
        ],
    );
    let seen = stopped_in_second_ignoring(Some(Signal::SIGHUP), &dir, &["check"]);
    assert!(
        seen.contains("check stopped early: stopped by SIGTERM"),
        "{seen}"
    );
}

/// A check that is stopped prints the errors it has found, in the file it is
/// checking and in others, though it would have printed them at its end; a
/// worker of a parallel check finds them, and never prints any itself
/// (SW-8137).
#[cfg(unix)]
#[test]
fn a_check_that_is_stopped_prints_the_errors_found_so_far() {
    let first = "namespace First\n\ntheorem wrong: 1 = 2 := byComputing\n";
    let second = format!(
        "namespace Second\n\nimport Std (Eq, Nat)\n\n\
         theorem wrongToo: 3 = 4 := byComputing\n\n{FOREVER}"
    );
    let dir = project(
        "found",
        &[
            ("stitchwort.yaml", "sources: [src]\n"),
            ("src/First.sw", first),
            ("src/Second.sw", &second),
        ],
    );
    let seen = stopped_in_second(&dir, &["check", "--jobs", "2"]);
    for line in [
        "proj/src/First.sw:3:25",
        "proj/src/Second.sw:5:28",
        "2 errors found before the check was stopped",
        "check stopped early: stopped by SIGTERM, while checking Second.slow",
    ] {
        assert!(seen.contains(line), "no `{line}` in:\n{seen}");
    }
}

/// A check that goes on for long says on a line of its own which errors it
/// has found, each once though a worker and the check after the workers both
/// find it; not one that another way of elaborating the proof got past
/// (SW-8233). A worker's is said once all that its namespace uses (`Good`)
/// has passed. A check that ends sooner says it in its report alone.
#[cfg(unix)]
#[test]
fn a_long_check_says_which_errors_it_has_found() {
    let first = "namespace First\n\nimport Std (Char, Nat)\n\n\
                 ability Src (t: Type) where\n  next: () → {Src t} t\n\n\
                 def Ph (u: Type) (n: Nat): Prop := n = n\n\n\
                 theorem ph ∀ (p: () → {Src t} a) (n: Nat): Ph t n := byComputing\n\n\
                 def natSrc(): {Src Nat} Nat := Src.next()\n\n\
                 theorem anotherWay: Ph Char 0 := ph natSrc 0\n\n\
                 theorem wrong: 1 = 2 := byComputing\n";
    let run = |test: &str, second: &str| {
        let second = format!(
            "namespace Second\n\nimport Good (one)\nimport Std (Eq, Nat)\n\n\
             theorem wrongToo: 3 = 4 := byComputing\n\n{second}"
        );
        let good = "namespace Good\n\nimport Std (Eq, Nat)\n\ntheorem one: 1 = 1 := byComputing\n";
        project(
            test,
            &[
                ("stitchwort.yaml", "sources: [src]\n"),
                ("src/First.sw", first),
                ("src/Good.sw", good),
                ("src/Second.sw", &second),
            ],
        )
    };
    let early = "note: found an error at ";
    let seen = stopped_in_second(&run("early", FOREVER), &["check", "--jobs", "2"]);
    let lines: Vec<&str> = seen.lines().filter(|l| l.starts_with(early)).collect();
    assert_eq!(lines.len(), 2, "{seen}");
    for at in ["proj/src/First.sw:16:25 (E-", "proj/src/Second.sw:6:28 (E-"] {
        let starts = format!("{early}{at}");
        assert!(lines.iter().any(|l| l.starts_with(&starts)), "{at}: {seen}");
    }
    let quick_project = run("quick", "");
    let start = std::time::Instant::now();
    let quick = stitchwort(&quick_project, &["check", "--jobs", "2", FRESH]);
    // On a loaded machine this check is a long one too.
    let ended_sooner = start.elapsed() < Duration::from_secs(5);
    let stderr = text(&quick.stderr);
    assert_eq!(quick.status.code(), Some(1), "{stderr}");
    assert!(stderr.contains("proj/src/First.sw:16:25"), "{stderr}");
    assert!(!ended_sooner || !stderr.contains(early), "{stderr}");
}

/// `count` to a number takes about 19 steps for each; a `let` with it is
/// checked by each way a declaration is tried in.
const COUNT: &str = "def count: Nat → Nat → Nat\n  | Zero, sum => sum\n  \
                     | Succ n, sum => count n (sum + 1)\n\n";
const BUSY: &str = "  let a := (byComputing: count 900000 0 = 900000)\n";

/// What a check says, once, of a declaration that takes long because one way
/// of checking it failed and others are being tried.
const TRYING: &str = "s so far: one way of checking it failed at ";

/// While a declaration that met an error is tried in other ways for long, a
/// line says that it is still being checked, and nothing is printed as an
/// error (SW-8582); a check that is stopped then prints it, once (SW-8376),
/// as how one way failed and not as an error of the program (SW-8789).
#[cfg(unix)]
#[test]
fn an_error_held_back_is_printed_when_the_check_is_stopped() {
    use nix::sys::signal::{Signal, kill};
    use nix::unistd::Pid;
    use std::io::{BufRead, BufReader, Read};

    let source = format!(
        "import Std (Eq, List, Nat)\n\n{COUNT}def bad (xs: List Nat): List Nat :=\n{}  \
         xs.map (x => True)\n",
        BUSY.repeat(8)
    );
    let dir = project("held", &[("held.sw", &source)]);
    let cache = RunCache::new();
    let mut child = Command::new(env!("CARGO_BIN_EXE_stitchwort"))
        .args(["check", "held.sw"])
        .args(cache.flags())
        .current_dir(&dir)
        .stdin(Stdio::null())
        .stdout(Stdio::null())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn stitchwort");
    let mut stderr = BufReader::new(child.stderr.take().unwrap());
    let mut seen = String::new();
    while !seen.contains(TRYING) {
        let read = stderr.read_line(&mut seen).expect("read stderr");
        assert_ne!(read, 0, "it never said that it tries other ways:\n{seen}");
    }
    assert!(!seen.contains("Error"), "{seen}");
    assert!(
        seen.contains("note: still checking `Main.bad`, for "),
        "{seen}"
    );
    kill(Pid::from_raw(child.id() as i32), Signal::SIGTERM).expect("send SIGTERM");
    stderr.read_to_string(&mut seen).expect("read stderr");
    let status = child.wait().expect("wait for stitchwort");
    assert_eq!(status.code(), Some(3), "{seen}");
    assert_eq!(seen.matches("─[ held.sw:16:").count(), 1, "{seen}");
    for line in [
        "Warning: one way of checking Main.bad failed: ",
        "the check was stopped while it was trying other ways: this is an error in Main.bad only \
         if they fail too",
        "check stopped early: stopped by SIGTERM, while checking Main.bad",
    ] {
        assert!(seen.contains(line), "no `{line}` in:\n{seen}");
    }
    assert!(!seen.contains("Error"), "{seen}");
    assert!(
        !seen.contains("found before the check was stopped"),
        "{seen}"
    );
}

/// A check whose proofs are all accepted prints no error on the way there,
/// however long the other ways take: only the line that says so, once, and
/// not that with `--json` (SW-8582).
#[test]
fn an_accepted_declaration_never_prints_an_error() {
    let source = format!(
        "import Std (Char, Eq, Nat)\n\n{COUNT}\
         ability Src (t: Type) where\n  next: () → {{Src t}} t\n\n\
         def Ph (u: Type) (n: Nat): Prop := n = n\n\n\
         theorem ph ∀ (p: () → {{Src t}} a) (n: Nat): Ph t n := byComputing\n\n\
         def natSrc(): {{Src Nat}} Nat := Src.next()\n\n\
         theorem anotherWay: Ph Char 0 :=\n{}  ph natSrc 0\n\n\
         test \"two\" := 1 + 1 == 2\n",
        BUSY.repeat(6)
    );
    let dir = project("taken-back", &[("back.sw", &source)]);
    let out = stitchwort(&dir, &["check", FRESH, "back.sw"]);
    let stderr = text(&out.stderr);
    assert_eq!(out.status.code(), Some(0), "{stderr}");
    let said = "note: still checking `Main.anotherWay`, for ";
    assert_eq!(stderr.matches(said).count(), 1, "{stderr}");
    assert_eq!(stderr.matches(TRYING).count(), 1, "{stderr}");
    assert!(
        !stderr.contains("Error") && !stderr.contains("(E-"),
        "{stderr}"
    );

    let out = stitchwort(&dir, &["test", FRESH, "--json", "back.sw"]);
    let stderr = text(&out.stderr);
    assert_eq!(out.status.code(), Some(0), "{stderr}");
    assert!(!stderr.contains(TRYING), "{stderr}");
}

/// Every error a long check says it has found is in its report too, where
/// the report leaves some out (SW-8233):
///
/// - One worker finds `Second`'s errors against the statements of `First`,
///   whose proofs the other works on for longer than a check is silent.
///   They fail, and the report says of `waits`, whose statement is stuck on
///   one of them, only that it waits. `wrongType`'s error holds whatever they
///   become, so the report has it.
/// - Of the uses of one ambiguous name in `Third`, the report has the first.
/// - Where `First` has a syntax error, the report has none of `Second`'s, so
///   the syntax error is all that is said.
#[test]
fn an_error_said_early_is_in_the_report() {
    let count = "def count: Nat → Nat → Nat\n  | Zero, sum => sum\n  \
                 | Succ n, sum => count n (sum + 1)\n\n";
    // `even` has no error of its own: it waits for `odd`, which runs out.
    let failing = "theorem even: ∀ (n: Nat) => n = n\n  | Zero => byComputing\n  \
                   | Succ n => (let other := odd n; byComputing)\n\n\
                   theorem odd: ∀ (n: Nat) => n = n\n  \
                   | Zero => (let big: count 3000000 0 = 5 := byComputing; byComputing)\n  \
                   | Succ n => (let other := even n; byComputing)\n\n\
                   theorem slowToo: count 3000000 0 = 5 := byComputing\n";
    let one = "namespace One\n\nimport Std (Nat)\n\ndef value: Nat := 1\n";
    let two = "namespace Two\n\nimport Std (Nat)\n\ndef value: Nat := 1\n";
    let third = "namespace Third\n\nimport One (..)\nimport Two (..)\nimport Std (Eq, Nat)\n\n\
                 theorem uses: value = 1 := byComputing\n\n\
                 theorem usesToo: value = 2 := byComputing\n";
    let wrong = "theorem wrong: 3 = 4 :=\n  let e := even 2\n  byComputing\n\n\
                 theorem wrongType: 3 = 4 := even 2\n\n\
                 theorem waits (f: (2 = 2) → Nat): f (even 2) = 3 := byComputing\n";
    let early = "note: found an error at ";
    let check = |test: &str, more_first: &str, more_second: &str| {
        let first = format!("namespace First\n\nimport Std (Eq, Nat)\n\n{count}{more_first}");
        let second = format!(
            "namespace Second\n\nimport First (count, even)\nimport Std (Eq, Nat)\n\n\
             {wrong}{more_second}"
        );
        let dir = project(
            test,
            &[
                ("stitchwort.yaml", "sources: [src]\n"),
                ("src/First.sw", &first),
                ("src/One.sw", one),
                ("src/Second.sw", &second),
                ("src/Third.sw", third),
                ("src/Two.sw", two),
            ],
        );
        let stderr = text(&stitchwort(&dir, &["check", "--jobs", "2", FRESH]).stderr);
        let said: Vec<String> = (stderr.lines())
            .filter_map(|line| Some(line.strip_prefix(early)?.split(' ').next()?.to_string()))
            .collect();
        (said, stderr)
    };

    let (said, stderr) = check("late", failing, "");
    for in_report in [
        "`even` depends on `odd`",
        "so `waits` can't be checked until it's fixed",
        "expected `3 = 4`, but this has type `2 = 2`",
        "and 1 more use in this file",
    ] {
        assert!(stderr.contains(in_report), "{in_report}: {stderr}");
    }
    for at in said {
        assert!(stderr.contains(&format!("─[ {at} ]")), "{at}: {stderr}");
    }

    let unparsed = "theorem even (n: Nat): n = n := byComputing\n\ndef broken (: Nat := 1\n";
    let slow = "\ntheorem slow: count 3000000 0 = 5 := byComputing\n";
    let (said, stderr) = check("unparsed", unparsed, slow);
    assert!(stderr.contains("W-AFTER-SYNTAX-ERROR"), "{stderr}");
    for at in said {
        assert!(at.starts_with("proj/src/First.sw:"), "{at}: {stderr}");
        assert!(stderr.contains(&format!("─[ {at} ]")), "{at}: {stderr}");
    }
}

/// A syntax error in a namespace that others use is known before any proof is
/// tried: a check that goes on for long says it, and one that is stopped
/// prints it first, and leaves out what follows from it, as a check that ends
/// does (SW-8831). It said only that `Cut` is unknown, with a type of the
/// library's to import, and nothing where the names were imported one by one.
#[cfg(unix)]
#[test]
fn a_check_that_is_stopped_prints_a_syntax_error_and_not_what_follows() {
    let first = "namespace First\n\nimport Std (List, Nat)\n\n\
                 type Short =\n  | MkShort (missing: Nat)\n\n\
                 theorem broken ∀ (_: Short …) (n: Nat): n = n := byComputing\n";
    let using = "def of (s: Short): Nat := s.missing\n\n\
                 theorem uses (n: Nat): n = n := broken 3 n\n\n";
    let named =
        format!("namespace Named\n\nimport First (Short, broken)\nimport Std (Nat)\n\n{using}");
    let second = format!(
        "namespace Second\n\nimport First (..)\nimport Std (Eq, Nat)\n\n{using}\
         def lost (c: Cut): Nat := 1\n\n{FOREVER}"
    );
    let dir = project(
        "syntax",
        &[
            ("stitchwort.yaml", "sources: [src]\n"),
            ("src/First.sw", first),
            ("src/Named.sw", &named),
            ("src/Second.sw", &second),
        ],
    );
    let seen = stopped_in_second(&dir, &["check", "--jobs", "2"]);
    let place = "proj/src/First.sw:8:28";
    let early = format!("note: found an error at {place} (E-PARSE: ");
    assert!(seen.contains(&early), "{seen}");
    let report = &seen[seen.find("[E-").expect("a report")..];
    assert!(report.starts_with("[E-PARSE]"), "{seen}");
    assert_eq!(report.matches("[E-PARSE]").count(), 1, "{seen}");
    for line in [
        "W-AFTER-SYNTAX-ERROR",
        "namespaces: `Second` (",
        "check stopped early: stopped by SIGTERM, while checking Second.slow",
    ] {
        assert!(report.contains(line), "no `{line}` in:\n{seen}");
    }
    for follows in ["E-UNKNOWN-NAME", "Std.Postgres"] {
        assert!(!seen.contains(follows), "`{follows}` in:\n{seen}");
    }
}

/// So with an import that brought nothing: a stopped check prints the import's
/// error, and not what only follows from it, as a check that ends does
/// (SW-8435). It printed that `one` is unknown and that `usesA` can't be
/// accepted, and no word of `Absent`.
#[cfg(unix)]
#[test]
fn a_check_that_is_stopped_prints_a_broken_import_and_not_what_follows() {
    let first = "namespace First\n\nimport Std (Nat)\n\ndef one: Nat := 1\n";
    let second = format!(
        "namespace Second\n\nimport Absent (..)\nimport First (one\n\nimport Std (Nat, Text)\n\n\
         def usesOne: Nat := one + 1\n\n\
         def usesA: Nat := usesOne + 1\n\ndef real: Nat := \"text\"\n\n{FOREVER}"
    );
    let dir = project(
        "import",
        &[
            ("stitchwort.yaml", "sources: [src]\n"),
            ("src/First.sw", first),
            ("src/Second.sw", &second),
        ],
    );
    let seen = stopped_in_second(&dir, &["check", "--jobs", "2"]);
    let report = &seen[seen.find("\n[E-").expect("a report")..];
    for told in ["[E-IMPORT-UNKNOWN]", "[E-PARSE]", "[E-TYPE-MISMATCH]"] {
        assert_eq!(report.matches(told).count(), 1, "`{told}` in:\n{seen}");
    }
    assert_eq!(report.matches("\n[E-").count(), 3, "{seen}");
}

/// It says a name that two imports bring once for the file, and a name that an
/// import lists and couldn't bring only at the import, as a check that ends
/// does (SW-9122). Each was an error at every use.
#[cfg(unix)]
#[test]
fn a_check_that_is_stopped_prints_an_ambiguous_name_and_a_missing_one_once() {
    let first = "namespace First\n\nimport Std (Nat)\n\ndef one: Nat := 1\n";
    let other = first.replace("First", "Other");
    let second = format!(
        "namespace Second\n\nimport First (..)\nimport First (gone)\nimport Other (..)\n\
         import Std (Nat, Text)\n\n\
         def usesOne: Nat := one\n\ndef again: Nat := one + one\n\n\
         def usesGone: Nat := gone\n\ndef goneAgain: Nat := gone + 1\n\n\
         def real: Nat := \"text\"\n\n{FOREVER}"
    );
    let dir = project(
        "ambiguous",
        &[
            ("stitchwort.yaml", "sources: [src]\n"),
            ("src/First.sw", first),
            ("src/Other.sw", &other),
            ("src/Second.sw", &second),
        ],
    );
    let seen = stopped_in_second(&dir, &["check", "--jobs", "2"]);
    let report = &seen[seen.find("\n[E-").expect("a report")..];
    for told in ["[E-IMPORT-UNKNOWN]", "[E-AMBIGUOUS]", "[E-TYPE-MISMATCH]"] {
        assert_eq!(report.matches(told).count(), 1, "`{told}` in:\n{seen}");
    }
    assert_eq!(report.matches("\n[E-").count(), 3, "{seen}");
}

/// It also prints what the namespaces it finished have to say besides
/// errors, under the project's settings, and names them; not what it has
/// found of that kind in the one it was checking (SW-8059).
#[cfg(unix)]
#[test]
fn a_check_that_is_stopped_reports_the_namespaces_it_finished() {
    // The lint is only for a file with no open goal.
    let first = "namespace First\n\nimport Std (List, Nat)\n\ndef one: Nat := 1\n";
    let middle = "namespace Middle\n\nimport First (one)\n\ntheorem later: one = 1 := ?\n";
    let second = format!(
        "namespace Second\n\nimport First (one)\nimport Middle (later)\nimport Std (Nat)\n\n\
         theorem laterToo: one = 1 := ?\n\n{FOREVER}"
    );
    let run = |test: &str, config: &str| {
        let dir = project(
            test,
            &[
                ("stitchwort.yaml", config),
                ("src/First.sw", first),
                ("src/Middle.sw", middle),
                ("src/Second.sw", &second),
            ],
        );
        stopped_in_second(&dir, &["lint"])
    };
    let seen = run("finished", "sources: [src]\n");
    for line in [
        "proj/src/Middle.sw:5:27",
        "`List` is imported but not used",
        "2 namespaces checked before it was stopped: `First`, `Middle`",
    ] {
        assert!(seen.contains(line), "no `{line}` in:\n{seen}");
    }
    // A note of what is still being checked may name a place there.
    assert!(!seen.contains("─[ proj/src/Second.sw"), "{seen}");
    let off = "sources: [src]\nlint:\n  levels:\n    unused-import: off\n";
    let seen = run("finished-off", off);
    assert!(!seen.contains("imported but not used"), "{seen}");
}
