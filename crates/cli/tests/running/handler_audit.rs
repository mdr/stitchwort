//! The handler runtime audit's programs
//! (docs/reviews/handler-runtime-audit.md, SW-7940) on every runner: the
//! reference evaluator, the machine with handler removal on and off
//! (`STITCHWORT_DIRECT=0`), native code, Node, and built executables, with
//! `build --optimize` where there is a clang. The sources are the audit's
//! own files, beside its report; what each must print is the reference
//! evaluator's output, kept there too.

use std::path::Path;

use super::build::{CACHE, have_cc, run_executable, stitchwort_with_env, text, work_dir};

macro_rules! audit {
    ($file:literal) => {
        include_str!(concat!(
            "../../../../docs/reviews/handler-runtime-audit/",
            $file
        ))
    };
}

/// A way to run a program: `stitchwort run FLAGS`, or `stitchwort build
/// FLAGS` and then the executable.
#[derive(Clone, Copy, Debug)]
struct Runner {
    build: bool,
    flags: &'static [&'static str],
    env: &'static [(&'static str, &'static str)],
}

const fn run(flags: &'static [&'static str]) -> Runner {
    Runner {
        build: false,
        flags,
        env: &[],
    }
}

const fn build(flags: &'static [&'static str]) -> Runner {
    Runner {
        build: true,
        flags,
        env: &[],
    }
}

/// Every runner this build and machine have, but `build --optimize`.
fn runners() -> Vec<Runner> {
    let mut all = vec![
        run(&["--reference"]),
        run(&["--machine"]),
        Runner {
            env: &[("STITCHWORT_DIRECT", "0")],
            ..run(&["--machine"])
        },
        run(&["--js"]),
    ];
    if cfg!(feature = "native") {
        all.push(run(&["--native"]));
    }
    if have_cc() {
        all.push(build(&["--machine"]));
        if cfg!(feature = "native") {
            all.push(build(&["--native"]));
        }
    }
    all
}

/// `build --optimize`, where there is a clang.
fn optimized() -> Option<Runner> {
    #[cfg(feature = "native")]
    if super::optimize::have_clang() {
        return Some(build(&["--optimize"]));
    }
    None
}

/// An exit code, standard output and standard error.
type Ran = (Option<i32>, String, String);

/// `file` of `dir` on `runner`, with no input.
fn ran(dir: &Path, runner: Runner, file: &str) -> Ran {
    let output = if runner.build {
        let exe = format!("{file}.exe");
        let mut args = vec!["build", file];
        args.extend_from_slice(runner.flags);
        args.extend_from_slice(&["--cache-dir", CACHE, "-o", &exe]);
        let built = stitchwort_with_env(dir, &args, b"", runner.env);
        assert!(
            built.status.success(),
            "{file}, {runner:?}: {}",
            text(&built.stderr)
        );
        run_executable(&dir.join(&exe), b"")
    } else {
        let mut args = vec!["run"];
        args.extend_from_slice(runner.flags);
        args.extend_from_slice(&["--cache-dir", CACHE, file]);
        stitchwort_with_env(dir, &args, b"", runner.env)
    };
    (
        output.status.code(),
        text(&output.stdout),
        text(&output.stderr),
    )
}

/// The programs that finish, and what each prints. `a1`: resumes used
/// twice, never, stored and called later. `a2`, `a6`: arrays updated in
/// place against stored resumes. `a3`: `Throw` and `Fail` crossing handlers,
/// and the order of effects in twelve shapes. `a4`: closures under several
/// handlers, catches that carry the state, recursion through a handler.
/// `a5`: the conditions the state-handler loop rests on. `h3`: host
/// operations around a computation resumed twice. `h4`: host operations
/// under `IO.simulate`.
const FINISH: [(&str, &str, &str); 8] = [
    ("a1", audit!("a1.sw.txt"), audit!("a1.expected.txt")),
    ("a2", audit!("a2.sw.txt"), audit!("a2.expected.txt")),
    ("a3", audit!("a3.sw.txt"), audit!("a3.expected.txt")),
    ("a4", audit!("a4.sw.txt"), audit!("a4.expected.txt")),
    ("a5", audit!("a5.sw.txt"), audit!("a5.expected.txt")),
    ("a6", audit!("a6.sw.txt"), audit!("a6.expected.txt")),
    ("h3", audit!("h3.sw.txt"), audit!("h3.expected.txt")),
    ("h4", audit!("h4.sw.txt"), audit!("h4.expected.txt")),
];

/// The programs that stop at a host operation no runner has, though nobody
/// reads its answer (`h1`; `h2` under a state handler whose code is compiled
/// as plain code): what is printed before it, and nothing after.
const STOP: [(&str, &str, &str); 2] = [
    ("h1", audit!("h1.sw.txt"), "before\n"),
    ("h2", audit!("h2.sw.txt"), "told 1\necho 5\n"),
];

/// A `?` reached under a handler, before the next operation (`q3`).
const HOLE: &str = audit!("q3.sw.txt");

fn sources(name: &str) -> std::path::PathBuf {
    let dir = work_dir(name);
    for (name, source, _) in FINISH.iter().chain(&STOP) {
        std::fs::write(dir.join(format!("{name}.sw")), source).expect("write the source");
    }
    std::fs::write(dir.join("q3.sw"), HOLE).expect("write the source");
    dir
}

fn check(dir: &Path, runner: Runner) {
    for (name, _, expected) in FINISH {
        let (code, out, err) = ran(dir, runner, &format!("{name}.sw"));
        assert_eq!(out, expected, "{name}, {runner:?}: {err}");
        assert_eq!(code, Some(0), "{name}, {runner:?}: {err}");
    }
    for (name, _, expected) in STOP {
        let (code, out, err) = ran(dir, runner, &format!("{name}.sw"));
        assert_eq!(out, expected, "{name}, {runner:?}: {err}");
        assert_eq!(code, Some(2), "{name}, {runner:?}: {err}");
        assert!(
            err.contains("[E-IO]") && err.contains("`probe.none`"),
            "{name}, {runner:?}: {err}"
        );
    }
}

// A test for each runner, so that each is short and they run side by side.

#[test]
fn handler_programs_on_the_reference_runner() {
    check(&sources("handler-audit-reference"), run(&["--reference"]));
}

#[test]
fn handler_programs_on_the_machine() {
    check(&sources("handler-audit-machine"), run(&["--machine"]));
}

#[test]
fn handler_programs_on_the_machine_without_handler_removal() {
    let runner = Runner {
        env: &[("STITCHWORT_DIRECT", "0")],
        ..run(&["--machine"])
    };
    check(&sources("handler-audit-general"), runner);
}

#[test]
fn handler_programs_under_node() {
    check(&sources("handler-audit-js"), run(&["--js"]));
}

#[cfg(feature = "native")]
#[test]
fn handler_programs_in_native_code() {
    check(&sources("handler-audit-native"), run(&["--native"]));
}

#[test]
fn handler_programs_in_a_built_machine_executable() {
    if !have_cc() {
        return;
    }
    check(
        &sources("handler-audit-build-machine"),
        build(&["--machine"]),
    );
}

#[cfg(feature = "native")]
#[test]
fn handler_programs_in_a_built_native_executable() {
    if !have_cc() {
        return;
    }
    check(&sources("handler-audit-build-native"), build(&["--native"]));
}

#[test]
fn handler_programs_in_optimized_native_code() {
    let Some(runner) = optimized() else {
        return;
    };
    check(&sources("handler-audit-optimize"), runner);
}

/// Reaching a `?` ends the program with status 1 however it is run, after
/// what it printed, with `E-UNREACHABLE` (SW-7957: a built executable ended
/// with 2).
#[test]
fn reaching_a_hole_ends_every_runner_with_status_1() {
    let dir = sources("handler-audit-hole");
    for runner in runners().into_iter().chain(optimized()) {
        let (code, out, err) = ran(&dir, runner, "q3.sw");
        assert_eq!(out, "before\n", "{runner:?}: {err}");
        assert!(err.contains("[E-UNREACHABLE]"), "{runner:?}: {err}");
        assert_eq!(code, Some(1), "{runner:?}: {err}");
    }
}

/// `sig1`: a signal during a host operation that waits (a 30 s pause),
/// performed inside a handler. Every runner leaves what was printed before
/// the pause and nothing after it. The audit's program, with a line on
/// standard error first, so that the test knows the run has started.
#[cfg(unix)]
#[test]
fn a_signal_during_a_host_operation_keeps_what_was_printed() {
    use nix::sys::signal::Signal;
    use std::io::{BufRead, BufReader};
    use std::os::unix::process::ExitStatusExt;
    use std::process::{Command, Stdio};
    let first = "  IO.print \"before\"\n";
    let source =
        audit!("sig1.sw.txt").replacen(first, &format!("  IO.printError \"started\"\n{first}"), 1);
    assert!(source.contains("IO.printError"), "{source}");
    let dir = work_dir("handler-audit-signal");
    std::fs::write(dir.join("sig1.sw"), source).expect("write the source");
    for runner in runners().into_iter().chain(optimized()) {
        let mut command = if runner.build {
            let mut args = vec!["build", "sig1.sw"];
            args.extend_from_slice(runner.flags);
            args.extend_from_slice(&["--cache-dir", CACHE, "-o", "sig1.exe"]);
            let built = stitchwort_with_env(&dir, &args, b"", runner.env);
            assert!(
                built.status.success(),
                "{runner:?}: {}",
                text(&built.stderr)
            );
            Command::new(dir.join("sig1.exe"))
        } else {
            let mut command = crate::common::cli_with("run", runner.flags);
            command.args(["--cache-dir", CACHE, "sig1.sw"]);
            command.envs(runner.env.iter().copied());
            command
        };
        let mut child = command
            .current_dir(&dir)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .expect("start the program");
        let mut errors = BufReader::new(child.stderr.take().unwrap());
        let mut line = String::new();
        while !line.contains("started") {
            line.clear();
            assert_ne!(
                errors.read_line(&mut line).unwrap(),
                0,
                "{runner:?}: the run ended early"
            );
        }
        // The two lines are printed and the pause begun by now.
        std::thread::sleep(std::time::Duration::from_millis(500));
        let pid = nix::unistd::Pid::from_raw(child.id().try_into().unwrap());
        nix::sys::signal::kill(pid, Signal::SIGTERM).expect("signal the program");
        let output = child.wait_with_output().expect("wait for the program");
        assert_eq!(text(&output.stdout), "before\ntold 1\n", "{runner:?}");
        let ended = output
            .status
            .signal()
            .map_or(output.status.code(), |s| Some(128 + s));
        assert_eq!(ended, Some(128 + Signal::SIGTERM as i32), "{runner:?}");
    }
}
