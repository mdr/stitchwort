//! `check` that stops before finishing says so and exits 3 (SW-4032): a
//! resource limit or a signal from outside (an outer `timeout`, or Ctrl-C).
//! An internal budget that gives up is an ordinary error, in a check that
//! finished, and still exits 1.

use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};
use std::time::Duration;

/// A project folder named `proj` in a fresh temporary folder for `test`.
fn project(test: &str, files: &[(&str, &str)]) -> PathBuf {
    let base = std::env::temp_dir().join(format!("stitchwort-early-{}-{test}", std::process::id()));
    let _ = std::fs::remove_dir_all(&base);
    let dir = base.join("proj");
    for (path, text) in files {
        let full = dir.join(path);
        std::fs::create_dir_all(full.parent().unwrap()).unwrap();
        std::fs::write(full, text).unwrap();
    }
    dir
}

fn stitchwort(cwd: &Path, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_stitchwort"))
        .args(args)
        .current_dir(cwd)
        .stdin(Stdio::null())
        .output()
        .expect("run stitchwort")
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
    let out = stitchwort(&dir, &["check", "--no-cache", "budget.sw"]);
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

/// A resource limit (a value too large to write out) stopped the check, and
/// the line says which declaration it was checking.
const RESOURCE: &str = "import Std (Eq, Nat)\n\n\
                        type Tree =\n  | Leaf (n: Nat)\n  | Node (left: Tree) (right: Tree)\n\n\
                        def grow: Nat → Tree → Tree\n  | Zero, tree => tree\n  \
                        | Succ n, tree => grow n (Node tree tree)\n\n\
                        theorem big (x: Nat) (t: Tree) (same: t = grow 30 (Leaf x)) \
                        (p: Tree → Prop) (h: p t): p (grow 30 (Leaf x)) :=\n\
                        \x20 rewrite same then h\n";

#[test]
fn a_check_stopped_by_a_resource_limit_says_where_and_exits_three() {
    let dir = project("resource", &[("resource.sw", RESOURCE)]);
    let out = stitchwort(&dir, &["check", "--no-cache", "resource.sw"]);
    let stderr = text(&out.stderr);
    assert_eq!(out.status.code(), Some(3), "{stderr}");
    assert!(
        stderr.contains("check stopped early: ran out of resources"),
        "no line saying it ran out:\n{stderr}"
    );
    assert!(
        stderr.contains("while checking `big`"),
        "the declaration isn't named:\n{stderr}"
    );
}

/// A check that takes long enough to signal: `isEven 3000000` runs past the
/// recursion limit, which takes seconds even in a debug build.
const SLOW: &str = "import Std (Eq, Nat)\n\n\
                    def flip: Bool → Bool\n  | True => False\n  | False => True\n\n\
                    def isEven: Nat → Bool\n  | Zero => True\n  | Succ n => flip (isEven n)\n\n\
                    theorem evenBig: isEven 3000000 = True := byComputing\n";

#[cfg(unix)]
#[test]
fn a_signal_that_stops_a_check_says_so_and_exits_three() {
    use nix::sys::signal::{Signal, kill};
    use nix::unistd::Pid;

    let dir = project("signal", &[("slow.sw", SLOW)]);
    let child = Command::new(env!("CARGO_BIN_EXE_stitchwort"))
        .args(["check", "--no-cache", "slow.sw"])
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

/// Runs `stitchwort ARGS` in the project `dir`, stops it with `SIGTERM` at
/// the first note that `Second.slow` is taking long, and gives what it
/// printed on standard error; it must exit 3.
#[cfg(unix)]
fn stopped_in_second(dir: &Path, args: &[&str]) -> String {
    use nix::sys::signal::{Signal, kill};
    use nix::unistd::Pid;
    use std::io::{BufRead, BufReader, Read};

    let mut child = Command::new(env!("CARGO_BIN_EXE_stitchwort"))
        .args(args)
        .current_dir(dir)
        .stdin(Stdio::null())
        .stdout(Stdio::null())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn stitchwort");
    let mut stderr = BufReader::new(child.stderr.take().unwrap());
    let mut seen = String::new();
    while !seen.contains("still checking `Second.slow`") {
        let read = stderr.read_line(&mut seen).expect("read stderr");
        assert_ne!(read, 0, "the check ended by itself:\n{seen}");
    }
    kill(Pid::from_raw(child.id() as i32), Signal::SIGTERM).expect("send SIGTERM");
    stderr.read_to_string(&mut seen).expect("read stderr");
    let status = child.wait().expect("wait for stitchwort");
    assert_eq!(status.code(), Some(3), "{seen}");
    seen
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
    assert!(!seen.contains("proj/src/Second.sw"), "{seen}");
    let off = "sources: [src]\nlint:\n  levels:\n    unused-import: off\n";
    let seen = run("finished-off", off);
    assert!(!seen.contains("imported but not used"), "{seen}");
}
