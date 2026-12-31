//! `stitchwort run`, end to end: the built command, with real standard input
//! and output (docs/proposals/text-and-io.md, "`main` and `stitchwort run`").
//! The runner's contract is tested in detail, in memory, in
//! `crates/driver/tests/projects/run.rs`.

use std::io::{BufRead, BufReader, Write};
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Output, Stdio};
use std::sync::Mutex;
use std::time::Duration;

use crate::common;
use crate::temp_folder::TempFolder;
use crate::temp_source::TempSource;

use stitchwort_cli::driver::Session;

/// Held while creating pipes and spawning children. On macOS, std makes a
/// pipe with `pipe` and then sets close-on-exec on each end in a second step
/// (no `pipe2`; std/src/sys/pipe/unix.rs), so a child spawned by another test
/// thread in between inherits the pipe's ends. That broke
/// `a_write_error_is_an_error`, which needs a pipe with no reader: a child
/// that inherited the read end kept it open, and the write succeeded.
static SPAWN: Mutex<()> = Mutex::new(());

/// The check cache the runs here share, so that the library replays from it
/// instead of being checked from source by each run (cache keys hold the
/// sources by content, and concurrent first writers are safe).
const CACHE: &str = concat!(env!("CARGO_TARGET_TMPDIR"), "/run-tests-cache");

/// Spawns `command` while holding [`SPAWN`].
fn spawn(command: &mut Command) -> Child {
    let _guard = SPAWN.lock().unwrap_or_else(|e| e.into_inner());
    command.spawn().expect("start stitchwort")
}

/// Writes `source` to a temporary file called `name`.
fn source_file(name: &str, source: &str) -> TempSource {
    TempSource::new("stitchwort-run", name, source)
}

fn example(name: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../examples/accept")
        .join(name)
}

/// Runs `stitchwort run path` with `input` piped to it.
fn run(path: &Path, input: &[u8]) -> Output {
    run_in(Path::new("."), path.as_os_str(), input)
}

/// Runs `stitchwort run target` in `cwd` with `input` piped to it: a file,
/// or a function of the project `cwd` is in, by its full name.
fn run_in(cwd: &Path, target: &std::ffi::OsStr, input: &[u8]) -> Output {
    let mut child = spawn(
        common::cli("run")
            .args(["--cache-dir", CACHE])
            .arg(target)
            .current_dir(cwd)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped()),
    );
    let mut stdin = child.stdin.take().unwrap();
    let input = input.to_vec();
    // A program that stops early doesn't read it all, so writing may fail.
    let writer = std::thread::spawn(move || {
        let _ = stdin.write_all(&input);
    });
    let output = child.wait_with_output().expect("run stitchwort");
    writer.join().unwrap();
    output
}

fn stdout(output: &Output) -> &str {
    std::str::from_utf8(&output.stdout).expect("output is UTF-8")
}

fn stderr(output: &Output) -> &str {
    std::str::from_utf8(&output.stderr).expect("errors are UTF-8")
}

/// Runs `path` with `input`, which must succeed: what it printed.
fn succeeds(path: &Path, input: &[u8]) -> String {
    let output = run(path, input);
    assert!(output.status.success(), "{}", stderr(&output));
    assert_eq!(stderr(&output), "");
    stdout(&output).to_string()
}

/// Runs `path` with `input`, which must fail with exit code `status` and
/// report `code`: what it printed before failing.
fn fails_with(path: &Path, input: &[u8], code: &str, status: i32) -> String {
    let output = run(path, input);
    assert_eq!(output.status.code(), Some(status), "{}", stderr(&output));
    assert!(
        stderr(&output).contains(&format!("[{code}]")),
        "expected {code}:\n{}",
        stderr(&output)
    );
    stdout(&output).to_string()
}

/// Runs `path` with `input`, which must fail while checking (exit code 1)
/// and report `code`: what it printed before failing.
fn fails(path: &Path, input: &[u8], code: &str) -> String {
    fails_with(path, input, code, 1)
}

/// Runs `path` with `input`, which must fail while running (exit code 2)
/// and report `code`: what it printed before failing.
fn fails_running(path: &Path, input: &[u8], code: &str) -> String {
    fails_with(path, input, code, 2)
}

#[test]
fn the_example_prints_what_simulate_records() {
    let path = example("adder.sw");
    let mut session = Session::new();
    session
        .load("adder.sw", &std::fs::read_to_string(&path).unwrap())
        .expect("the example checks");
    for lines in [
        &[][..],
        &["Ada"],
        &["Ada", "1", "2", "x", " 39 ", "", "5"],
        &["Ada", "1", "2"],
        &["", "", ""],
        &["\u{1F600}", "007"],
    ] {
        let expected: String = session
            .simulate(lines)
            .unwrap()
            .iter()
            .map(|p| format!("{p}\n"))
            .collect();
        for ending in ["\n", "\r\n"] {
            let input: String = lines.iter().map(|l| format!("{l}{ending}")).collect();
            assert_eq!(succeeds(&path, input.as_bytes()), expected, "{input:?}");
        }
    }
}

/// `STITCHWORT_DUMP_IR=<name>` prints that definition's lowered IR to standard
/// error before the run, and only that definition's (SW-6630).
/// Arguments for the program without the `--` before them (SW-7678).
#[test]
fn arguments_without_the_dashes_are_told_where_they_go() {
    let refused = |arguments: &[&str]| {
        let output = common::cli("run").args(arguments).output();
        let output = output.expect("start stitchwort");
        assert_eq!(output.status.code(), Some(2), "{output:?}");
        stderr(&output).to_string()
    };
    let tip = "the program's own arguments go after `--`: `stitchwort run sum.sw -- 3 4`";
    let said = refused(&["sum.sw", "3", "4"]);
    assert!(said.contains("unexpected argument '3'"), "{said}");
    assert!(said.contains(tip), "{said}");
    let said = refused(&["--js", "sum.sw", "3", "4", "--strict"]);
    assert!(said.contains(tip), "{said}");
    // An option may be one of `run`'s, misspelt.
    let said = refused(&["sum.sw", "--strct"]);
    assert!(!said.contains("the program's own arguments"), "{said}");
}

#[test]
fn dump_ir_prints_the_named_definition() {
    let path = source_file(
        "dump-ir.sw",
        "def countDown (n: Nat) (acc: Nat): Nat := match n with\n  \
         | 0 => acc\n  \
         | Succ k => countDown k (acc + 2)\n\n\
         def main (): {IO} () := IO.print (Show.toText (countDown 3 0))\n",
    );
    let mut command = common::cli("run");
    command
        .args(["--cache-dir", CACHE])
        .arg(&path)
        .env("STITCHWORT_DUMP_IR", "countDown")
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    let output = spawn(&mut command)
        .wait_with_output()
        .expect("run stitchwort");
    assert!(output.status.success(), "{}", stderr(&output));
    assert_eq!(stdout(&output), "6\n");
    let errors = stderr(&output);
    assert!(errors.contains("countDown(v0, v1)"), "{errors}");
    assert!(!errors.contains("entry"), "{errors}");
}

/// `STITCHWORT_DUMP_IR_RAW=<name>` prints that definition's IR before the
/// optimiser passes, to standard error, and only that definition's (SW-6659).
#[test]
fn dump_ir_raw_prints_the_named_definition_before_optimising() {
    let path = source_file(
        "dump-ir-raw.sw",
        "def addUp (n: Nat) (acc: Nat): Nat := match n with\n  \
         | 0 => acc\n  \
         | Succ k => addUp k (acc + 2)\n\n\
         def main (): {IO} () := IO.print (Show.toText (addUp 3 0))\n",
    );
    let mut command = common::cli("run");
    command
        .args(["--cache-dir", CACHE])
        .arg(&path)
        .env("STITCHWORT_DUMP_IR_RAW", "addUp")
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    let output = spawn(&mut command)
        .wait_with_output()
        .expect("run stitchwort");
    assert!(output.status.success(), "{}", stderr(&output));
    assert_eq!(stdout(&output), "6\n");
    let errors = stderr(&output);
    assert!(errors.contains("addUp(v0, v1)"), "{errors}");
    assert!(!errors.contains("entry"), "{errors}");
}

/// `STITCHWORT_DIRECT_RESIDUALS=1` says of a handler that stays in the code as
/// written, but that the direct code reads itself, that it does: `deep`'s catch
/// is a `match` where it runs (SW-7634).
#[test]
fn a_catch_that_direct_code_reads_is_said_to_be_read() {
    let path = source_file(
        "direct-residuals.sw",
        r#"import Std (Fail, IO, Nat, State)

def down: Nat → {State Nat, Fail} Nat
  | Zero => Fail.fail "bottom ${State.get ()}"
  | Succ m =>
    State.modify (n => n + 1)
    down m + 1

def deep (n: Nat): Nat :=
  let (s, r) := State.run 0 (() => Fail.toResult (() => down n))
  match r with
    | Ok k => k
    | Err _ => s

def main(): {IO} () := IO.print "${deep (IO.args().length + 3)}"
"#,
    );
    let mut command = common::cli("run");
    command
        .args(["--cache-dir", CACHE, "--machine"])
        .arg(&path)
        .env("STITCHWORT_DIRECT_RESIDUALS", "1")
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    let output = spawn(&mut command)
        .wait_with_output()
        .expect("run stitchwort");
    assert!(output.status.success(), "{}", stderr(&output));
    assert_eq!(stdout(&output), "3\n");
    let errors = stderr(&output);
    let said: Vec<&str> = (errors.lines())
        .filter(|line| line.starts_with("handler left in Main.deep"))
        .collect();
    assert!(!said.is_empty(), "{errors}");
    for line in said {
        assert!(
            line.contains("not in direct code, which reads it"),
            "{errors}"
        );
    }
}

#[test]
fn the_example_session() {
    assert_eq!(
        succeeds(&example("adder.sw"), b"Ada\n1\n2\nx\n 39 \n\n"),
        "What's your name?\n\
         Hello, Ada! Type numbers to add, one per line, and an empty line to stop.\n  \
         total: 1\n  \
         total: 3\n\
         \"x\" isn't a number; skipped\n  \
         total: 42\n\
         The sum is 42. Goodbye, Ada.\n"
    );
}

/// A call whose function an expression works out prints what the same call by
/// name does, in a callback whose result type the call settles and in the
/// branches of an `if` or a `match`: the example prints each pair's lines
/// twice.
#[test]
fn a_computed_call_in_a_callback_or_a_branch_runs_as_a_named_one_does() {
    let printed = succeeds(&example("computed-call-in-callback.sw"), b"");
    let callback = "start callback\nran x\nend callback\n2\n";
    let map = "item 1\nran map\nitem 2\nran map\n[1, 1]\n";
    let branches = "ran then\nran then, a value in else\nran else, a value in then\nran match arm\n\
                    ran let with a type\nafter the lets\nran line\n5\n";
    assert_eq!(
        printed,
        format!("{callback}{callback}{map}{map}False False\n{branches}{branches}")
    );
}

/// The prompt appears before the program waits for input: output is flushed
/// before every read, even though standard output is a pipe.
#[test]
fn the_prompt_appears_before_the_program_reads() {
    // Before the clock below starts.
    let adder = example("adder.sw");
    super::build::checked(Path::new("."), &adder.to_string_lossy(), CACHE);
    let mut child = spawn(
        Command::new(env!("CARGO_BIN_EXE_stitchwort"))
            .args(["run", "--cache-dir", CACHE])
            .arg(&adder)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::null()),
    );
    let mut stdout = BufReader::new(child.stdout.take().unwrap());
    let (send, receive) = std::sync::mpsc::channel();
    let reader = std::thread::spawn(move || {
        let mut line = String::new();
        stdout.read_line(&mut line).expect("read the prompt");
        send.send(line).unwrap();
        stdout
    });
    let prompt = receive.recv_timeout(Duration::from_secs(60));
    // Answer (or give up), so the program finishes either way.
    drop(child.stdin.take());
    child.wait().expect("run stitchwort");
    reader.join().unwrap();
    assert_eq!(prompt.as_deref(), Ok("What's your name?\n"));
}

/// Echoes each line in brackets, and keeps reading after the end of input.
const ECHO: &str = r#"
def showLine : Option Text -> Text
  | None => "<end>"
  | Some l  => "[" ++ l ++ "]"

def echo : Nat -> {IO} ()
  | 0      => ()
  | Succ n =>
    IO.print (showLine (IO.readLine ()))
    echo n

def main () : {IO} () := echo 3
"#;

#[test]
fn reading_real_standard_input() {
    let echo = source_file("echo.sw", ECHO);
    for (input, expected) in [
        (&b""[..], "<end>\n<end>\n<end>\n"),
        (b"a", "[a]\n<end>\n<end>\n"),
        (b"a\nb", "[a]\n[b]\n<end>\n"),
        (b"a\r\nb\r\n", "[a]\n[b]\n<end>\n"),
        (b"a\r\n\r\nb", "[a]\n[]\n[b]\n"),
        (b"\n", "[]\n<end>\n<end>\n"),
        (b"a\rb\r", "[a\rb\r]\n<end>\n<end>\n"),
        (
            "h\u{E9}llo \u{1F600}\n".as_bytes(),
            "[h\u{E9}llo \u{1F600}]\n<end>\n<end>\n",
        ),
        (b"x\0y\n", "[x\0y]\n<end>\n<end>\n"),
    ] {
        assert_eq!(succeeds(&echo, input), expected, "{input:?}");
    }
}

const READ_ALL: &str = r#"
def main () : {IO} () :=
  IO.print ("<" ++ IO.readAll () ++ ">")
"#;

const READ_MIXED: &str = r#"
def showLine : Option Text -> Text
  | None => "<end>"
  | Some l  => "[" ++ l ++ "]"

def main () : {IO} () :=
  IO.print (showLine (IO.readLine ()))
  IO.print ("<" ++ IO.readAll () ++ ">")
  IO.print (showLine (IO.readLine ()))
"#;

#[test]
fn read_all_gives_standard_input_verbatim() {
    let path = source_file("read-all.sw", READ_ALL);
    for (input, expected) in [
        (&b""[..], "<>\n"),
        (b"a\nb\n", "<a\nb\n>\n"),
        (b"a\r\nb\r\n", "<a\r\nb\r\n>\n"),
        (b"a\r\nb", "<a\r\nb>\n"),
        ("h\u{E9}llo\n".as_bytes(), "<h\u{E9}llo\n>\n"),
    ] {
        assert_eq!(succeeds(&path, input), expected, "{input:?}");
    }
}

#[test]
fn read_all_after_read_line_gives_the_rest_and_nothing_remains() {
    let path = source_file("read-mixed.sw", READ_MIXED);
    assert_eq!(succeeds(&path, b"a\r\nb\r\nc"), "[a]\n<b\r\nc>\n<end>\n");
    assert_eq!(succeeds(&path, b""), "<end>\n<>\n<end>\n");
}

#[test]
fn invalid_utf8_for_read_all_is_an_error() {
    let path = source_file("read-all-utf8.sw", READ_ALL);
    assert_eq!(fails_running(&path, b"a\nb\n\xff", "E-IO"), "");
    assert!(
        stderr(&run(&path, b"a\nb\n\xff")).contains("line 3 of standard input isn't valid UTF-8")
    );
}

#[test]
fn invalid_utf8_input_is_an_error() {
    let echo = source_file("echo-utf8.sw", ECHO);
    let printed = fails_running(&echo, b"ok\n\xff\nmore\n", "E-IO");
    assert_eq!(printed, "[ok]\n");
    assert!(
        stderr(&run(&echo, b"ok\n\xff\n")).contains("line 2 of standard input isn't valid UTF-8")
    );
}

#[test]
fn a_write_error_is_an_error() {
    let path = source_file("print.sw", "def main () : {IO} () := IO.print \"hello\"\n");
    // Standard output is a pipe that nobody reads.
    // The pipe and the spawn happen under `SPAWN`, so no other child can
    // inherit the read end before it's closed.
    let child = {
        let _guard = SPAWN.lock().unwrap_or_else(|e| e.into_inner());
        let (reader, writer) = std::io::pipe().expect("a pipe");
        drop(reader);
        Command::new(env!("CARGO_BIN_EXE_stitchwort"))
            .args(["run", "--cache-dir", CACHE])
            .arg(&path)
            .stdin(Stdio::null())
            .stdout(writer)
            .stderr(Stdio::piped())
            .spawn()
            .expect("start stitchwort")
    };
    let output = child.wait_with_output().expect("run stitchwort");
    assert_eq!(output.status.code(), Some(2));
    let errors = String::from_utf8(output.stderr).unwrap();
    assert!(
        errors.contains("[E-IO]") && errors.contains("can't write standard output"),
        "{errors}"
    );
}

#[test]
fn a_pure_main_runs() {
    let path = source_file("pure.sw", "def main () : () := ()\n");
    assert_eq!(succeeds(&path, b"unread\n"), "");
}

#[test]
fn a_program_that_doesnt_check_isnt_run() {
    let path = source_file("ill-typed.sw", "def main () : {IO} () := IO.print 3\n");
    assert_eq!(fails(&path, b"", "E-TYPE-MISMATCH"), "");
}

#[test]
fn a_program_needs_a_main() {
    let path = source_file("no-main.sw", "def start () : {IO} () := IO.print \"hi\"\n");
    assert_eq!(fails(&path, b"", "E-NO-MAIN"), "");
}

#[test]
fn main_must_have_the_right_type() {
    let path = source_file(
        "main-type.sw",
        "ability Abort where\n  \
         abort : () -> {Abort} ()\n\n\
         def main () : {IO, Abort} () := abort ()\n",
    );
    assert_eq!(fails(&path, b"", "E-MAIN-TYPE"), "");
    insta::assert_snapshot!(
        stderr(&run(&path, b"")).replace(path.to_str().unwrap(), "main-type.sw")
    );
}

/// A `main` that may fail, as every AoC day's does: it reads a line, and
/// fails on `bad`.
const FAILING_MAIN: &str = "import Std (Fail)

def main(): {IO, Fail} () :=
  let line := IO.readLine ()
  if line == Option.Some \"bad\" then Fail.fail \"the input was bad\" else IO.print \"fine\"
";

/// The failure's message is printed on standard error, and the exit code is 1.
fn fails_with_message(output: &Output) {
    assert_eq!(output.status.code(), Some(1), "{}", stderr(output));
    assert_eq!(stdout(output), "");
    assert_eq!(stderr(output), "error: the input was bad\n");
}

// SW-434: `run` refused every `{IO, Fail}` main, since the wrapper that
// handles `Fail` (`Std.Fail.recover (m => Some m) …`, `driver::run`) stopped
// checking: the pure handler's body fixed the row it shares with the
// program to `Empty`.
#[test]
fn a_main_that_may_fail_runs() {
    let path = source_file("may-fail.sw", FAILING_MAIN);
    assert_eq!(succeeds(&path, b"ok\n"), "fine\n");
    fails_with_message(&run(&path, b"bad\n"));
}

#[test]
fn a_project_function_that_may_fail_runs() {
    let dir = TempFolder::new("stitchwort-run-project");
    std::fs::create_dir_all(dir.join("src/Day")).expect("create project");
    std::fs::write(dir.join("stitchwort.yaml"), "").expect("write project file");
    std::fs::write(
        dir.join("src/Day/Day.sw"),
        format!("namespace Day\n\n{FAILING_MAIN}"),
    )
    .expect("write source");
    let name = std::ffi::OsStr::new("Day.main");
    let output = run_in(&dir, name, b"ok\n");
    assert!(output.status.success(), "{}", stderr(&output));
    assert_eq!(stdout(&output), "fine\n");
    fails_with_message(&run_in(&dir, name, b"bad\n"));
}

// SW-435: a `main` with `Fail` used to be wrapped in `Std.Fail.recover (m =>
// Some m) …`, which wrote `Option Text` with `Text` as the program saw it.
// The runner performs `Fail` itself now (docs/proposals/partial-stage-2.md),
// and the call it builds names nothing the program can shadow.
#[test]
fn a_main_that_may_fail_runs_whatever_the_program_declares() {
    let path = source_file(
        "shadowed-text.sw",
        "import Std (Fail)\n\ndef Text : Type := Nat\n\ndef main(): {IO, Fail} () := ()\n",
    );
    assert_eq!(succeeds(&path, b""), "");
}

/// `main` may be `{IO, Fail, Partial}`, or any part of it, but nothing more.
#[test]
fn a_main_may_have_fail_with_partial_and_nothing_else() {
    for (name, row) in [
        ("io-fail-partial.sw", "{IO, Fail, Partial}"),
        ("fail-partial.sw", "{Fail, Partial}"),
        ("partial-fail.sw", "{Partial, Fail}"),
    ] {
        let path = source_file(
            name,
            &format!("import Std (Fail)\n\ndef main(): {row} () := ()\n"),
        );
        assert_eq!(succeeds(&path, b""), "", "{row}");
    }
    let path = source_file(
        "fail-partial-log.sw",
        "import Std (Fail)\n\n\
         ability Log where\n  \
         log: Text -> {Log} ()\n\n\
         def main(): {IO, Fail, Partial, Log} () := Log.log \"hi\"\n",
    );
    let output = run(&path, b"");
    assert_eq!(output.status.code(), Some(1), "{}", stderr(&output));
    assert!(
        stderr(&output).contains("[E-MAIN-TYPE]")
            && stderr(&output).contains(
                "`() -> {IO} ()` or `() -> {IO} ExitStatus`, with either of `Fail` and `Partial`"
            ),
        "{}",
        stderr(&output)
    );
}

/// Runs `stitchwort run [flag] path` with `input` piped to it, for each of
/// the three runners: machine, `--js` and `--reference`. Each run's stdout,
/// stderr and exit status.
fn run_three_ways(path: &Path, input: &[u8]) -> Vec<(&'static str, String, String, Option<i32>)> {
    ["", "--js", "--reference"]
        .into_iter()
        .map(|flag| {
            let flags: Vec<&str> = Some(flag).filter(|f| !f.is_empty()).into_iter().collect();
            let mut command = common::cli_with("run", &flags);
            command.args(["--cache-dir", CACHE]);
            let mut child = spawn(
                command
                    .arg(path)
                    .stdin(Stdio::piped())
                    .stdout(Stdio::piped())
                    .stderr(Stdio::piped()),
            );
            let mut stdin = child.stdin.take().unwrap();
            let input = input.to_vec();
            let writer = std::thread::spawn(move || {
                let _ = stdin.write_all(&input);
            });
            let output = child.wait_with_output().expect("run stitchwort");
            writer.join().unwrap();
            (
                flag,
                stdout(&output).to_string(),
                stderr(&output).to_string(),
                output.status.code(),
            )
        })
        .collect()
}

/// Every runner prints `stdout`, then `stderr` on standard error, and exits
/// with `status`.
fn same_three_ways(path: &Path, input: &[u8], out: &str, err: &str, status: i32) {
    for (flag, got_out, got_err, got_status) in run_three_ways(path, input) {
        let what = format!(
            "{} {flag} with {:?}",
            path.display(),
            String::from_utf8_lossy(input)
        );
        assert_eq!(got_out, out, "{what}\n{got_err}");
        assert_eq!(got_err, err, "{what}");
        assert_eq!(got_status, Some(status), "{what}");
    }
}

/// SW-7907: a derived `==` and `<` leave a proof field out, the same on
/// every runner.
#[test]
fn derived_comparisons_with_proof_fields_agree_on_every_runner() {
    let path = source_file(
        "proof_fields.sw",
        r#"
import Std (Nat, List)

type Shape =
  | Circle (r: Nat) (round: 1 ≤ r)
  | Rect (w: Nat) (h: Nat) (solid: 1 ≤ w ∧ 1 ≤ h)
  | Dot

def shapes: List Shape :=
  [Rect 2 1 (byComputing, byComputing), Dot, Circle 3 byComputing, Circle 1 byComputing]

def main(): {IO} () :=
  IO.print "${shapes.sort}"
  IO.print "${shapes.map (shape => shape == Circle 3 byComputing)}"
  IO.print "${shapes.map (shape => (shape < Rect 1 5 (byComputing, byComputing): Bool))}"
"#,
    );
    let printed = "[Circle 1, Circle 3, Rect 2 1, Dot]\n\
        [False, False, True, False]\n\
        [False, False, True, True]\n";
    same_three_ways(&path, b"", printed, "", 0);
}

// Partial stage 2 (docs/proposals/partial-stage-2.md): `main` may be
// `{IO, Fail, Partial}`, and the runner performs `Fail` itself, as it
// performs `IO.print`.

/// A partial read loop that fails on a bad line: what it printed stays, the
/// message goes to standard error, and the exit status is 1, alike on every
/// runner.
#[test]
fn a_partial_main_that_may_fail_runs_three_ways() {
    let path = example("main-fail-partial.sw");
    same_three_ways(
        &path,
        b"1\n2\n",
        "total so far 1\ntotal so far 3\nsum 3\n",
        "",
        0,
    );
    same_three_ways(
        &path,
        b"1\n2\nx\n4\n",
        "total so far 1\ntotal so far 3\n",
        "error: expected a whole number, got 'x'\n",
        1,
    );
    // Failing before printing anything.
    same_three_ways(
        &path,
        b"x\n",
        "",
        "error: expected a whole number, got 'x'\n",
        1,
    );
}

/// A failure a million calls deep in partial recursion, with a million
/// callers waiting on it, and one after a million iterations of a tail
/// loop: neither overflows, on any runner.
#[test]
fn a_failure_deep_in_partial_recursion_doesnt_overflow() {
    let path = example("main-fail-partial-deep.sw");
    same_three_ways(
        &path,
        b"descend\n1000000\n",
        "going 1000000 deep\n",
        "error: hit the bottom\n",
        1,
    );
    same_three_ways(
        &path,
        b"countdown\n1000000\n",
        "going 1000000 deep\n",
        "error: counted down to 0\n",
        1,
    );
}

/// The `{IO, Fail}` examples behave as before stage 2, now that the runner
/// performs `Fail` rather than a `Fail.recover` wrapper handling it.
#[test]
fn a_total_main_that_may_fail_runs_three_ways() {
    same_three_ways(
        &example("main-fail.sw"),
        b"",
        "reading the numbers\n",
        "error: expected a whole number, got 'x3'\n",
        1,
    );
    same_three_ways(
        &example("main-fail-ok.sw"),
        b"",
        "reading the numbers\ntotal 6\n",
        "",
        0,
    );
}

/// `Fail.toResult` takes a partial program, and is then partial itself: its
/// row `{Fail | e}` has a divergence index (lane D of
/// docs/proposals/partial-handlers.md, D1255). The machine and JS runners
/// run a handler around partial code from lane C of that note; until then,
/// the reference runner.
#[test]
fn fail_can_be_handled_around_partial_code() {
    let path = source_file(
        "handled-partial.sw",
        "import Std (Fail, Result)\n\n\
         def search (n: Nat): {Fail, Partial} Nat :=\n  \
         if n > 1000 then Fail.fail \"gave up\" else if n * n == 1764 then n else search (n + 1)\n\n\
         def main(): {IO, Partial} () :=\n  \
         match Fail.toResult (() => search 0) with\n    \
         | Ok n => IO.print \"found ${n}\"\n    \
         | Err message => IO.print message\n",
    );
    let reference = run_three_ways(&path, b"")
        .into_iter()
        .find(|(flag, ..)| *flag == "--reference")
        .expect("the reference runner");
    assert_eq!(
        (reference.1.as_str(), reference.3),
        ("found 42\n", Some(0)),
        "{}",
        reference.2
    );
}

/// The same handler around total code is total: `main` needn't say
/// `Partial`, and every runner runs it.
#[test]
fn fail_handled_around_total_code_runs_everywhere() {
    let path = source_file(
        "handled-total.sw",
        "import Std (Fail, Result)\n\n\
         def step (n: Nat): {IO, Fail} Nat :=\n  \
         IO.print \"step ${n}\"\n  \
         if n > 2 then Fail.fail \"too big\" else n + 1\n\n\
         def main(): {IO} () :=\n  \
         match Fail.toResult (() => step 3) with\n    \
         | Ok n => IO.print \"ok ${n}\"\n    \
         | Err message => IO.print \"error: ${message}\"\n",
    );
    same_three_ways(&path, b"", "step 3\nerror: too big\n", "", 0);
}

#[test]
fn a_missing_file_is_an_error() {
    let output = run(Path::new("no/such/file.sw"), b"");
    assert_eq!(output.status.code(), Some(1));
    assert!(stderr(&output).contains("can't read"));
}

// Partial programs (docs/proposals/partial.md): loops with no bound.

/// The adder reads until the end of its input, however long: five times
/// the bound its fuelled version (adder-fuel.sw) stops at.
#[test]
fn a_partial_main_reads_until_the_end_of_its_input() {
    let mut input = String::from("Ada\n");
    for n in 1..=5000 {
        input.push_str(&format!("{n}\n"));
    }
    let printed = succeeds(&example("adder.sw"), input.as_bytes());
    assert!(
        printed.ends_with("  total: 12502500\nThe sum is 12502500. Goodbye, Ada.\n"),
        "{}",
        &printed[printed.len().saturating_sub(200)..]
    );
    // The fuelled version stops counting after 1000 lines.
    let fuelled = succeeds(&example("adder-fuel.sw"), input.as_bytes());
    assert!(
        fuelled.ends_with("The sum is 500500. Goodbye, Ada.\n"),
        "{fuelled}"
    );
}

#[test]
fn cat_copies_its_input() {
    let input: String = (0..2000).map(|i| format!("line {i}\n\n")).collect();
    assert_eq!(succeeds(&example("cat.sw"), input.as_bytes()), input);
    assert_eq!(succeeds(&example("cat.sw"), b""), "");
    assert_eq!(
        succeeds(&example("cat.sw"), b"no line ending"),
        "no line ending\n"
    );
}

#[test]
fn collatz_counts_its_steps() {
    assert_eq!(
        succeeds(&example("collatz.sw"), b""),
        "27 reaches 1 in 111 steps\n"
    );
}

#[test]
fn a_match_in_a_partial_function_is_lifted() {
    assert_eq!(
        succeeds(&example("partial-match.sw"), b""),
        "found 4 from 2\n"
    );
}

/// A partial `main` that never finishes runs until it's stopped: the
/// runner has no limit on ticks, and each step between them has its own
/// budget.
#[test]
fn an_endless_partial_main_runs_until_stopped() {
    // Output is flushed before every read, so `started` shows.
    let path = source_file(
        "spin.sw",
        "import Std (Nat)\n\n\
         def spin (n : Nat) : {Partial} Nat := spin (n + 1)\n\n\
         def main () : {IO, Partial} () :=\n  \
         IO.print \"started\"\n  \
         let l := IO.readLine ()\n  \
         IO.print (Nat.toText (spin 0))\n",
    );
    let mut child = spawn(
        Command::new(env!("CARGO_BIN_EXE_stitchwort"))
            .args(["run", "--cache-dir", CACHE])
            .arg(&path)
            .stdin(Stdio::null())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped()),
    );
    let mut stdout = BufReader::new(child.stdout.take().unwrap());
    let mut line = String::new();
    stdout.read_line(&mut line).expect("read the first line");
    assert_eq!(line, "started\n");
    std::thread::sleep(Duration::from_secs(2));
    let running = child.try_wait().expect("check the child");
    child.kill().expect("stop it");
    child.wait().expect("wait for it");
    assert!(running.is_none(), "it stopped by itself: {running:?}");
}

/// SW-280: a program that imports none of the library files holding the
/// natives' definitions (`Text.length`, `Nat.toInt`, ...) runs. Binding the
/// natives asked the registry for those library built-ins, and the debug
/// assertion that library built-ins are reached only through the loader
/// panicked. A test binary is a debug build, so it exercises the assertion.
#[test]
fn a_program_that_loads_no_native_library_files_runs() {
    let path = source_file(
        "no-natives.sw",
        "import Std (IO, Nat)\n\ndef main(): {IO} () :=\n  IO.print (\"n: \" ++ Nat.toText 3)\n",
    );
    assert_eq!(succeeds(&path, b""), "n: 3\n");
}

/// Copies the directory `from` into `to`, recursively.
fn copy_tree(from: &Path, to: &Path) {
    std::fs::create_dir_all(to).expect("create the copy");
    for entry in std::fs::read_dir(from).expect("read the directory") {
        let path = entry.expect("an entry").path();
        let target = to.join(path.file_name().unwrap());
        if path.is_dir() {
            copy_tree(&path, &target);
        } else {
            std::fs::copy(&path, &target).expect("copy a file");
        }
    }
}

/// SW-145: with `STITCHWORT_STD_DIR` set, `stitchwort run` reads the
/// standard library from that directory as it is now: an edit to a library
/// function's body is seen with no rebuild, also through the check cache
/// (its keys have the text read), and an error in a library file names it
/// by its place in the library, `std/Nat/Iterate.sw`, wherever the copy is
/// (SW-1145).
#[test]
fn std_dir_reads_the_library_from_disk() {
    let folder = TempFolder::new("stitchwort-std-dir");
    let std = folder.join("std");
    copy_tree(
        &Path::new(env!("CARGO_MANIFEST_DIR")).join("../elab/src/std"),
        &std,
    );
    let iterate = std.join("Nat/Iterate.sw");
    let original = std::fs::read_to_string(&iterate).unwrap();
    let with_probe = |body: &str| {
        let text = format!("{original}\ndef Nat.stdDirProbe (n: Nat): Nat := {body}\n");
        std::fs::write(&iterate, text).unwrap();
    };
    let program = source_file(
        "std-dir.sw",
        "import Std (IO, Nat)\n\ndef main(): {IO} () :=\n  IO.print (Nat.toText (Nat.stdDirProbe 41))\n",
    );
    let cache = folder.join("cache");
    let run_with_std = || {
        let _guard = SPAWN.lock().unwrap_or_else(|e| e.into_inner());
        common::cli("run")
            .arg("--cache-dir")
            .arg(&cache)
            .arg(&program)
            .env("STITCHWORT_STD_DIR", &std)
            .stdin(Stdio::null())
            .output()
            .expect("run stitchwort")
    };
    with_probe("n + 1");
    let output = run_with_std();
    assert_eq!(stdout(&output), "42\n", "{}", stderr(&output));
    // The same cache directory: the edited file's entry is a miss.
    with_probe("n + 2");
    let output = run_with_std();
    assert_eq!(stdout(&output), "43\n", "{}", stderr(&output));
    with_probe("n + True");
    let output = run_with_std();
    assert_eq!(output.status.code(), Some(1), "{}", stderr(&output));
    let shown = "std/Nat/Iterate.sw";
    assert!(
        stderr(&output).contains(shown),
        "the error names {shown}:\n{}",
        stderr(&output)
    );
}

/// SW-1146: `core/Builtins.sw` documents `Quot.mk` with a signature the
/// kernel checks against the built-in, so one that drifts stops the core
/// loading, naming the declaration.
#[test]
fn a_documented_built_in_signature_that_drifts_is_refused() {
    let std = TempFolder::new("stitchwort-builtins");
    copy_tree(
        &Path::new(env!("CARGO_MANIFEST_DIR")).join("../elab/src/std"),
        &std,
    );
    let file = std.join("core/Builtins.sw");
    let original = std::fs::read_to_string(&file).unwrap();
    let signature = "def Quot.mk: [a: Type] → [r: a → a → Prop] → (x: a) → Quot a r";
    assert!(
        original.contains(signature),
        "the test's copy of the signature"
    );
    let program = source_file("builtins-drift.sw", "def n: Nat := 1\n");
    let check = |text: &str| {
        std::fs::write(&file, text).unwrap();
        let _guard = SPAWN.lock().unwrap_or_else(|e| e.into_inner());
        Command::new(env!("CARGO_BIN_EXE_stitchwort"))
            .arg("check")
            .arg(&program)
            .env("STITCHWORT_STD_DIR", &std)
            .stdin(Stdio::null())
            .output()
            .expect("run stitchwort")
    };
    let output = check(&original);
    assert!(output.status.success(), "{}", stderr(&output));
    // A result that isn't the quotient the form makes.
    let output = check(&original.replace(
        signature,
        "def Quot.mk: [a: Type] → [r: a → a → Prop] → (x: a) → a",
    ));
    assert!(!output.status.success());
    let shown = stderr(&output);
    assert!(
        shown.contains("E-BUILTIN") && shown.contains("`Quot.mk`"),
        "{shown}"
    );
}

/// `IO.randomSeed` gives a fresh 64-bit number each run.
#[test]
fn the_random_seed_is_fresh_each_run() {
    let path = source_file(
        "seed.sw",
        "import Std (IO, Nat)\ndef main () : {IO} () := IO.print (Nat.toText (IO.randomSeed ()))\n",
    );
    let seeds: Vec<u64> = (0..3)
        .map(|_| {
            let output = run(&path, b"");
            assert!(output.status.success(), "{}", stderr(&output));
            String::from_utf8(output.stdout)
                .unwrap()
                .trim()
                .parse()
                .expect("a 64-bit number")
        })
        .collect();
    assert!(seeds[0] != seeds[1] || seeds[1] != seeds[2], "{seeds:?}");
}

/// `IO.args` gives the arguments after `--`, flags among them; `run`'s own
/// flags come before it. On the machine and as native code.
#[test]
fn the_arguments_after_a_double_dash_are_the_programs() {
    let path = source_file(
        "args.sw",
        "import Std (IO, List, Text)\ndef main () : {IO} () := IO.print (Text.joinWith (IO.args ()) \"|\")\n",
    );
    let run_with = |flags: &[&str], args: &[&str]| {
        let output = common::cli_with("run", flags)
            .args(["--cache-dir", CACHE])
            .arg(&path)
            .args(args)
            .output()
            .expect("run stitchwort");
        assert!(output.status.success(), "{}", stderr(&output));
        String::from_utf8(output.stdout).unwrap()
    };
    assert_eq!(run_with(&[], &[]), "\n");
    assert_eq!(run_with(&[], &["--", "11", "a b", "--js"]), "11|a b|--js\n");
    if cfg!(feature = "native") {
        assert_eq!(run_with(&["--native"], &["--", "x", "y"]), "x|y\n");
    }
}

/// SW-863: the list builders run in constant stack, so a list longer than the
/// 2,000,000-frame limit goes through them (calls modulo a constructor are
/// loops on the fast runtime, `stitchwort_rt::trmc`, and in the JS
/// generator's loops). A frame per element would be `E-RESOURCE` here. A
/// callback that performs abilities in a row such as `{IO}` isn't covered:
/// it still uses a frame per element on the fast runtime.
#[test]
fn list_builders_run_on_two_million_elements() {
    let path = source_file(
        "builders-deep.sw",
        "import Std (List, Nat)\n\
         def inc(x: Nat): Nat := x + 1\n\
         def even(x: Nat): Bool := if x % 2 == 0 then True else False\n\
         def n(xs: List Nat): Text := Nat.toText (List.length xs)\n\
         def main(): {IO} () :=\n  \
           let xs := List.range 0 2100000\n  \
           let _ := IO.print (n (List.map xs inc))\n  \
           let _ := IO.print (n (List.filter xs even))\n  \
           let _ := IO.print (n (xs ++ xs))\n  \
           IO.print (n (List.concat [xs, xs]))\n",
    );
    let want = "2100000\n1050000\n4200000\n4200000\n";
    let run_with = |flags: &[&str]| {
        let output = common::cli_with("run", flags)
            .args(["--cache-dir", CACHE])
            .arg(&path)
            .output()
            .expect("run stitchwort");
        assert!(output.status.success(), "{flags:?}: {}", stderr(&output));
        String::from_utf8(output.stdout).unwrap()
    };
    assert_eq!(run_with(&[]), want);
    if Command::new("node").arg("--version").output().is_ok() {
        assert_eq!(run_with(&["--js"]), want);
    }
    if cfg!(feature = "native") {
        assert_eq!(run_with(&["--native"]), want);
    }
}

/// `if h: a ∧ b` runs `b` only if `a` is true, and `if h: a ∨ b` only if `a`
/// is false, as the conditions without the name do (SW-7547), and `=` on
/// lists and pairs stops at the first difference. JavaScript's is
/// `run_js::the_right_side_of_a_condition_is_skipped`.
///
/// Where the left side doesn't settle it, the right side decides: the second
/// line, each condition with a right side that holds and one that doesn't.
///
/// `deep k` is a frame per number, so running it for the `k` given is
/// `E-RESOURCE`, not a test that hangs; so was `=` on lists this long when
/// the tails were compared before the heads were looked at. The last line
/// compares them in `main` itself, beside what it performs (SW-7625).
#[test]
fn the_right_side_of_a_named_condition_is_skipped() {
    let path = source_file(
        "skips-named-condition.sw",
        "import Std (List)

def deep (k: Nat): Nat := match k with
  | 0 => 3
  | Succ m => deep m + 1 - 1

def both (n k want: Nat): Nat := if h: n = 1 ∧ deep k = want then 1 else 0

def either (n k want: Nat): Nat := if h: n = 0 ∨ deep k = want then 1 else 0

def nested (n k: Nat): Nat :=
  let m := k + n
  if h: (n = 0 ∨ deep m ∈ [1, 2, 3]) ∧ ¬(n = 1 ∧ deep m = 3) then 1 else 0

def Guard (n k: Nat): Prop := n = 1 ∧ (deep k = 3 ∨ deep k = 4)

def named (n k: Nat): Nat := if h: Guard n k then 1 else 0

def same (xs ys: List Nat): Nat := if h: (0, xs) = (0, ys) then 1 else 0

def main(): {IO} () :=
  let n := IO.readAll().length
  let k := 1000000000
  let xs := List.replicate (n + 2100000) 7
  IO.print \"${both n k 3} ${either n k 3} ${nested n k} ${named n k}\"
  let one := n + 1
  IO.print \"${both one 2 3} ${both one 2 4} ${either one 2 3} ${either one 2 4}\"
  IO.print \"${same [1, ..xs] [2, ..xs]} ${same xs (List.replicate (n + 2100000) 7)}\"
  if h: xs = List.replicate (n + 2100000) 7 then IO.print \"equal\" else IO.print \"not equal\"
",
    );
    let mut routes = vec!["--machine"];
    if cfg!(feature = "native") {
        routes.push("--native");
    }
    for route in routes {
        let output = common::cli_with("run", &[route])
            .args(["--cache-dir", CACHE])
            .arg(&path)
            .stdin(std::process::Stdio::null())
            .output()
            .expect("run stitchwort");
        assert!(output.status.success(), "{route}: {}", stderr(&output));
        assert_eq!(
            String::from_utf8(output.stdout).unwrap(),
            "0 1 1 0\n1 0 1 0\n0 1\nequal\n",
            "{route}"
        );
    }
}

/// A run that `timeout` (`SIGTERM`) or Ctrl-C (`SIGINT`) ends keeps what the
/// program had already printed, with standard output a pipe, which doesn't
/// flush as a terminal does (SW-1635).
#[cfg(unix)]
fn a_signal_keeps_the_output_so_far(flags: &[&str], signal: nix::sys::signal::Signal) {
    let path = source_file(
        "interrupted.sw",
        "import Std (IO, Nat)\n\n\
         def spin: Nat -> Nat -> Nat\n  \
           | 0, acc => acc\n  \
           | Succ n, acc => spin n (acc + 1)\n\n\
         def main(): {IO} () :=\n  \
           IO.printError \"started\"\n  \
           IO.print \"Part 1: hello\"\n  \
           IO.print (Nat.toText (spin 100000000000 0))\n",
    );
    let mut child = spawn(
        common::cli_with("run", flags)
            .args(["--cache-dir", CACHE])
            .arg(&path)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped()),
    );
    // `started` is written just before the line is printed; the signal
    // comes once the run has surely printed it and is looping.
    let mut errors = BufReader::new(child.stderr.take().unwrap());
    let mut line = String::new();
    while !line.contains("started") {
        line.clear();
        assert_ne!(
            errors.read_line(&mut line).unwrap(),
            0,
            "the run ended early"
        );
    }
    std::thread::sleep(Duration::from_millis(500));
    let pid = nix::unistd::Pid::from_raw(child.id().try_into().unwrap());
    nix::sys::signal::kill(pid, signal).expect("signal the run");
    let output = child.wait_with_output().expect("run stitchwort");
    assert_eq!(stdout(&output), "Part 1: hello\n", "{flags:?}, {signal}");
    use std::os::unix::process::ExitStatusExt;
    let ended = output
        .status
        .signal()
        .map_or(output.status.code(), |s| Some(128 + s));
    assert_eq!(ended, Some(128 + signal as i32), "{flags:?}, {signal}");
}

/// A run started ignoring `SIGHUP`, as under `nohup`, carries on after one.
#[cfg(unix)]
#[test]
fn a_run_ignoring_a_signal_carries_on() {
    carries_on_after_a_hangup("--machine");
}

/// So does one in Node, which doesn't ignore by itself what it was started
/// ignoring: a terminal that closes sends it the signal too (SW-7543).
#[cfg(unix)]
#[test]
fn a_js_run_ignoring_a_signal_carries_on() {
    carries_on_after_a_hangup("--js");
}

/// Runs a program that waits for a line, with `runner` and ignoring
/// `SIGHUP`, sends `SIGHUP` to its process group, then the line.
#[cfg(unix)]
fn carries_on_after_a_hangup(runner: &str) {
    use nix::sys::signal::Signal;
    use std::io::Write;
    use std::os::unix::process::CommandExt;
    let path = source_file(
        "ignoring.sw",
        "import Std (IO, Text)\n\n\
         def main(): {IO} () :=\n  \
           IO.printError \"started\"\n  \
           match IO.readLine() with\n    \
             | Some l => IO.print \"got ${l}\"\n    \
             | None => IO.print \"nothing\"\n",
    );
    let mut command = common::cli_with("run", &[runner]);
    command
        .args(["--cache-dir", CACHE])
        .arg(&path)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .process_group(0);
    crate::signals::ignoring(&mut command, Some(Signal::SIGHUP));
    let mut child = spawn(&mut command);
    let mut errors = BufReader::new(child.stderr.take().unwrap());
    let mut line = String::new();
    while !line.contains("started") {
        line.clear();
        assert_ne!(
            errors.read_line(&mut line).unwrap(),
            0,
            "the run ended early"
        );
    }
    let pid = nix::unistd::Pid::from_raw(child.id().try_into().unwrap());
    nix::sys::signal::killpg(pid, Signal::SIGHUP).expect("signal the run");
    // Time for the signal to end a run that heeds it.
    std::thread::sleep(Duration::from_millis(500));
    // A run that this ends may be gone before the line is written.
    let _ = child.stdin.take().unwrap().write_all(b"a line\n");
    let output = child.wait_with_output().expect("run stitchwort");
    assert_eq!(stdout(&output), "got a line\n", "{}", output.status);
    assert!(output.status.success(), "{}", output.status);
}

/// A `stitchwort` started in a process group of its own, killed with what it
/// started when this is dropped.
#[cfg(unix)]
struct Group(Child);

#[cfg(unix)]
impl Group {
    fn id(&self) -> nix::unistd::Pid {
        nix::unistd::Pid::from_raw(self.0.id().try_into().unwrap())
    }

    /// Reads standard error up to the line `started`, which the program
    /// writes itself.
    fn wait_until_started(&mut self) {
        let mut errors = BufReader::new(self.0.stderr.take().unwrap());
        let mut line = String::new();
        while line != "started\n" {
            line.clear();
            let read = errors.read_line(&mut line).unwrap();
            assert_ne!(read, 0, "the run ended early");
        }
    }
}

#[cfg(unix)]
impl Drop for Group {
    fn drop(&mut self) {
        // The child isn't waited for before this, so that the group's
        // number is still its own.
        let _ = nix::sys::signal::killpg(self.id(), nix::sys::signal::Signal::SIGKILL);
        let _ = self.0.wait();
    }
}

/// `run --js` killed with `SIGKILL`, which it can't act on, takes Node with
/// it, though the program computes without a pause. Node has the other end
/// of standard output, so that ends when Node does. (SW-7664: Node ran on
/// for good.) And Node removes the folder that `stitchwort` had made for the
/// run (SW-9001: it stayed).
#[cfg(unix)]
#[test]
fn node_ends_when_a_js_run_is_killed() {
    let temporary = common::Temporary::new("run-js-killed");
    kill_a_js_run(&temporary.0, || {
        assert_eq!(names(&temporary.0).len(), 1, "the run's folder");
    });
    assert_eq!(names(&temporary.0), Vec::<String>::new());
}

/// Node removes that folder alone: not a folder, or what a link leads to,
/// that has come to be at its path, though it holds files of the same names.
#[cfg(unix)]
#[test]
fn a_killed_js_run_leaves_a_folder_that_is_not_its_own() {
    for link in [false, true] {
        let temporary = common::Temporary::new(if link {
            "run-js-killed-link"
        } else {
            "run-js-killed-folder"
        });
        let other = temporary.0.join("other");
        kill_a_js_run(&temporary.0, || {
            let made = temporary.0.join(&names(&temporary.0)[0]);
            let files = names(&made);
            assert!(files.contains(&"program.mjs".to_string()), "{files:?}");
            std::fs::rename(&made, temporary.0.join("moved")).unwrap();
            std::fs::create_dir(&other).unwrap();
            for name in ["program.mjs", "run.mjs", "error.txt"] {
                std::fs::write(other.join(name), "somebody else's").unwrap();
            }
            if link {
                std::os::unix::fs::symlink(&other, &made).unwrap();
            } else {
                std::fs::rename(&other, &made).unwrap();
                std::os::unix::fs::symlink(&made, &other).unwrap();
            }
        });
        assert_eq!(
            names(&other),
            ["error.txt", "program.mjs", "run.mjs"],
            "a link: {link}"
        );
        assert_eq!(names(&temporary.0).len(), 3, "a link: {link}");
    }
}

/// Node knows the pipe whose end is `stitchwort`'s by any inode. One from 2^63
/// up, as macOS gives half of its pipes, it took for another's: the pipe wasn't
/// watched, and Node ran on (SW-9252).
#[cfg(unix)]
#[test]
fn node_ends_with_a_pipe_of_a_large_inode() {
    use std::os::fd::{AsRawFd, OwnedFd};
    use std::os::unix::fs::MetadataExt;
    use std::os::unix::process::CommandExt;
    const LARGE: u64 = 1 << 63;
    let temporary = common::Temporary::new("run-js-large-inode");
    // The launcher of any program, then a program that never ends.
    let path = source_file("quick.sw", "import Std (IO)\n\ndef main(): {IO} () := ()\n");
    let made = common::cli_with("run", &["--js"])
        .args(["--cache-dir", CACHE])
        .arg(&path)
        .env("STITCHWORT_RUN_JS_DIR", &temporary.0)
        .stdin(Stdio::null())
        .output()
        .expect("run stitchwort");
    assert!(made.status.success(), "{made:?}");
    std::fs::write(
        temporary.0.join("program.mjs"),
        "import { writeSync } from \"node:fs\";\nwriteSync(2, \"started\\n\");\nfor (;;);\n",
    )
    .unwrap();
    // Those with other inodes stay open, or the next would have the same.
    let mut others = Vec::new();
    let (read, inode, write) = loop {
        let (read, write) = std::io::pipe().expect("a pipe");
        let read = std::fs::File::from(OwnedFd::from(read));
        let inode = read.metadata().unwrap().ino();
        if inode >= LARGE || others.len() == 64 {
            break (read, inode, write);
        }
        others.push((read, write));
    };
    assert!(inode >= LARGE || !cfg!(target_os = "macos"), "{inode}");
    rustix::io::fcntl_setfd(&read, rustix::io::FdFlags::empty()).unwrap();
    let option = stitchwort_js::run::PARENT_PIPE;
    let mut run = Group(spawn(
        Command::new("node")
            .arg(temporary.0.join("run.mjs"))
            .arg(format!("{option}{}:{inode}", read.as_raw_fd()))
            .arg(temporary.0.join("error.txt"))
            .stdin(Stdio::null())
            .stdout(Stdio::null())
            .stderr(Stdio::piped())
            .process_group(0),
    ));
    run.wait_until_started();
    drop(write);
    let deadline = std::time::Instant::now() + Duration::from_secs(60);
    while run.0.try_wait().unwrap().is_none() {
        assert!(
            std::time::Instant::now() < deadline,
            "Node still runs a minute after the pipe ended"
        );
        std::thread::sleep(Duration::from_millis(20));
    }
}

/// The names in `folder`, in order.
#[cfg(unix)]
fn names(folder: &Path) -> Vec<String> {
    let mut names: Vec<String> = std::fs::read_dir(folder)
        .expect("read the folder")
        .map(|entry| entry.unwrap().file_name().into_string().unwrap())
        .collect();
    names.sort();
    names
}

/// Runs a program that prints a line and then computes, with `run --js` and
/// `temporary` for its temporary files; does `before` once it computes;
/// kills `stitchwort`; and waits for Node to end, the line written out.
#[cfg(unix)]
fn kill_a_js_run(temporary: &Path, before: impl FnOnce()) {
    use std::os::unix::process::CommandExt;
    let path = source_file(
        "killed.sw",
        "import Std (IO, Nat)\n\n\
         def spin: Nat -> Nat -> Nat\n  \
           | 0, acc => acc\n  \
           | Succ n, acc => spin n (acc + 1)\n\n\
         def main(): {IO} () :=\n  \
           IO.print \"before\"\n  \
           IO.printError \"started\"\n  \
           IO.print (Nat.toText (spin 100000000000 0))\n",
    );
    let mut run = Group(spawn(
        common::cli_with("run", &["--js"])
            .args(["--cache-dir", CACHE])
            .arg(&path)
            .env("TMPDIR", temporary)
            .stdin(Stdio::null())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .process_group(0),
    ));
    run.wait_until_started();
    before();
    let mut output = run.0.stdout.take().unwrap();
    let (send, ended) = std::sync::mpsc::channel();
    std::thread::spawn(move || {
        let mut said = String::new();
        let _ = std::io::Read::read_to_string(&mut output, &mut said);
        let _ = send.send(said);
    });
    nix::sys::signal::kill(run.id(), nix::sys::signal::Signal::SIGKILL).expect("kill the run");
    // It takes milliseconds; the program would compute for an hour.
    let said = ended
        .recv_timeout(Duration::from_secs(60))
        .expect("Node still runs a minute after `stitchwort` was killed");
    assert_eq!(said, "before\n");
}

/// `timeout` signals the whole process group, and `stitchwort` passes its
/// own signal on, so Node gets it twice: what the program had printed is
/// still written out, though the pipe is full until its reader comes, after
/// the second signal. (SW-8999: that cut the output off, every time.) The
/// writing has half a second, so a machine too busy to give the reader its
/// turn in that is given another try.
#[cfg(unix)]
#[test]
fn a_signal_to_the_group_keeps_a_js_run_s_output() {
    let mut written = Vec::new();
    while written.len() < 4 && written.last() != Some(&30_000) {
        written.push(written_after_a_signal_to_the_group());
    }
    assert_eq!(written.last(), Some(&30_000), "{written:?}");
}

/// How much of a line of 30,000 letters, printed before the program began
/// to compute, a reader finds that comes 50 ms after the signal.
#[cfg(unix)]
fn written_after_a_signal_to_the_group() -> usize {
    use std::os::unix::process::CommandExt;
    let (mut output, mut full) = std::io::pipe().expect("a pipe");
    rustix::io::ioctl_fionbio(&full, true).expect("not to wait");
    while full.write(&[b'a'; 4096]).is_ok() {}
    rustix::io::ioctl_fionbio(&full, false).expect("to wait");
    let path = source_file(
        "signalled-group.sw",
        "import Std (IO, Nat, Text)\n\n\
         def spin: Nat -> Nat -> Nat\n  \
           | 0, acc => acc\n  \
           | Succ n, acc => spin n (acc + 1)\n\n\
         def main(): {IO} () :=\n  \
           IO.printError \"started\"\n  \
           IO.print (Text.repeat \"b\" 30000)\n  \
           IO.print (Nat.toText (spin 100000000000 0))\n",
    );
    let mut run = Group(spawn(
        common::cli_with("run", &["--js"])
            .args(["--cache-dir", CACHE])
            .arg(&path)
            .stdin(Stdio::null())
            .stdout(full)
            .stderr(Stdio::piped())
            .process_group(0),
    ));
    run.wait_until_started();
    // For the line to be printed, just after `started`.
    std::thread::sleep(Duration::from_millis(500));
    nix::sys::signal::killpg(run.id(), nix::sys::signal::Signal::SIGTERM).expect("signal the run");
    std::thread::sleep(Duration::from_millis(50));
    let mut said = String::new();
    std::io::Read::read_to_string(&mut output, &mut said).unwrap();
    said.matches('b').count()
}

/// A text of two million letters is more than a pipe holds, so the program is
/// still writing it when the signal comes: a reader that takes the rest in
/// time finds all of it, and a line printed before it, on every runner.
/// (SW-9008: `--js` cut it off at once, the others after 0.2 s.) The writing
/// has half a second, so a machine too busy to give the reader its turn in
/// that is given another try.
#[cfg(unix)]
#[test]
fn a_signal_does_not_cut_off_a_large_text() {
    a_signal_leaves_a_large_text_whole("large-text.sw", "print");
}

/// The same on standard error (SW-9040).
#[cfg(unix)]
#[test]
fn a_signal_does_not_cut_off_a_large_error() {
    a_signal_leaves_a_large_text_whole("large-error.sw", "printError");
}

/// `print` is what the program writes its large text with.
#[cfg(unix)]
fn a_signal_leaves_a_large_text_whole(file: &str, print: &str) {
    let path = source_file(
        file,
        &format!(
            "import Std (IO, Nat, Text)\n\n\
             def spin: Nat -> Nat -> Nat\n  \
               | 0, acc => acc\n  \
               | Succ n, acc => spin n (acc + 1)\n\n\
             def main(): {{IO}} () :=\n  \
               IO.{print} \"first\"\n  \
               IO.{print} (Text.repeat \"b\" 2000000)\n  \
               IO.{print} (Nat.toText (spin 100000000000 0))\n"
        ),
    );
    let whole = "first\n".len() + 2_000_001;
    for runner in ["--native", "--machine", "--js"] {
        if runner == "--native" && !cfg!(feature = "native") {
            continue;
        }
        let mut written = Vec::new();
        while written.len() < 4 && written.last() != Some(&whole) {
            written.push(written_when_signalled_part_way(runner, print, &path));
        }
        assert_eq!(written.last(), Some(&whole), "{runner}: {written:?}");
    }
}

/// How many bytes of a run's output, on the stream `print` writes to, its
/// reader finds that takes the first 100,000, signals the run, and takes the
/// rest 350 ms later.
#[cfg(unix)]
fn written_when_signalled_part_way(runner: &str, print: &str, path: &Path) -> usize {
    use std::io::Read;
    use std::os::unix::process::CommandExt;
    let on_errors = print == "printError";
    let piped_if = |piped| if piped { Stdio::piped() } else { Stdio::null() };
    let mut run = Group(spawn(
        common::cli_with("run", &[runner])
            .args(["--cache-dir", CACHE])
            .arg(path)
            .stdin(Stdio::null())
            .stdout(piped_if(!on_errors))
            .stderr(piped_if(on_errors))
            .process_group(0),
    ));
    let mut output: Box<dyn Read> = if on_errors {
        Box::new(run.0.stderr.take().unwrap())
    } else {
        Box::new(run.0.stdout.take().unwrap())
    };
    let mut said = vec![0; 100_000];
    output.read_exact(&mut said).expect("the text's beginning");
    nix::sys::signal::killpg(run.id(), nix::sys::signal::Signal::SIGTERM).expect("signal the run");
    std::thread::sleep(Duration::from_millis(350));
    output.read_to_end(&mut said).expect("the rest");
    said.len()
}

/// A program that asked for a clean stop is ended a second after its limit.
/// Where nobody reads what it prints, that end waits half a second for it,
/// and a further signal ends the wait at once, whichever of the threads that
/// wait for one the system gives it to (SW-9040). Lost, it leaves the run to
/// end 1.5 s after the first signal or later, never sooner; a slow machine
/// can only make an end later, so one of four tries is enough.
#[cfg(unix)]
#[test]
fn a_second_signal_past_the_stop_limit_ends_the_run_at_once() {
    use nix::sys::signal::{Signal, kill};
    use std::io::Read;
    let path = source_file(
        "stop-unread.sw",
        "import Std (Duration, IO, Net, Text)\n\n\
         def main(): {IO} () :=\n  \
           Net.stopCleanly (Duration.ofMillis 1)\n  \
           IO.print (Text.repeat \"b\" 2000000)\n",
    );
    let lost = Duration::from_millis(1500);
    let mut took = Vec::new();
    while took.len() < 4 && took.last().is_none_or(|took| *took >= lost) {
        let mut run = Group(spawn(
            common::cli_with("run", &["--machine"])
                .args(["--cache-dir", CACHE])
                .arg(&path)
                .stdin(Stdio::null())
                .stdout(Stdio::piped())
                .stderr(Stdio::null()),
        ));
        let mut output = run.0.stdout.take().unwrap();
        output.read_exact(&mut [0; 1000]).expect("the beginning");
        let since = std::time::Instant::now();
        kill(run.id(), Signal::SIGTERM).expect("ask it to stop");
        std::thread::sleep(Duration::from_millis(1150));
        // Refused if the run has ended already, which `took` then says.
        let _ = kill(run.id(), Signal::SIGTERM);
        let _ = run.0.wait();
        took.push(since.elapsed());
    }
    assert!(took.last().is_some_and(|took| *took < lost), "{took:?}");
}

/// Runs `source` on the machine with `flags` until it says `started`, sends
/// it SIGTERM at each of `at` milliseconds after that while it still runs, and
/// says how long after the first it ended. `None`: not within a minute.
/// What it writes after `started` nobody reads.
#[cfg(unix)]
fn time_to_end(file: &str, source: &str, flags: &[&str], at: &[u64]) -> Option<Duration> {
    use std::io::Read;
    let path = source_file(file, source);
    let mut run = Group(spawn(
        common::cli_with("run", &["--machine"])
            .args(flags)
            .args(["--cache-dir", CACHE])
            .arg(&path)
            .stdin(Stdio::null())
            .stdout(Stdio::null())
            .stderr(Stdio::piped()),
    ));
    // Kept open and unread to the end.
    let mut errors = run.0.stderr.take().unwrap();
    // What is said of an empty library cache comes first.
    let (mut said, mut byte) = (Vec::new(), [0]);
    while !said.ends_with(b"started\n") {
        errors.read_exact(&mut byte).expect("the beginning");
        said.push(byte[0]);
    }
    let since = std::time::Instant::now();
    for at in at {
        std::thread::sleep(Duration::from_millis(*at).saturating_sub(since.elapsed()));
        // Refused if the run has ended, which the time then says.
        let _ = nix::sys::signal::kill(run.id(), nix::sys::signal::Signal::SIGTERM);
    }
    while since.elapsed() < Duration::from_secs(60) {
        if run.0.try_wait().expect("ask after the run").is_some() {
            return Some(since.elapsed());
        }
        std::thread::sleep(Duration::from_millis(5));
    }
    None
}

/// A supervisor that signals both the process group and the process sends a
/// program two signals for one stop. The second takes nothing from the time
/// that the program asked for (SW-9049: it ended at once): 1 ms here, and the
/// second that any program has beyond its limit. A slow machine may send the
/// two too far apart, so one of four tries is enough. A signal later than
/// that ends the run at once, though the first came twice.
#[cfg(unix)]
#[test]
fn the_first_signal_again_leaves_a_clean_stop_its_time() {
    let stopping = |limit: &str| {
        format!(
            "import Std (Duration, IO, Nat, Net)\n\n\
             def spin: Nat -> Nat -> Nat\n  \
               | 0, acc => acc\n  \
               | Succ n, acc => spin n (acc + 1)\n\n\
             def main(): {{IO}} () :=\n  \
               Net.stopCleanly ({limit})\n  \
               IO.printError \"started\"\n  \
               IO.print (Nat.toText (spin 100000000000 0))\n"
        )
    };
    let whole = Duration::from_secs(1);
    let mut took = Vec::new();
    while took.len() < 4 && !took.last().is_some_and(|took| *took >= Some(whole)) {
        let short = stopping("Duration.ofMillis 1");
        took.push(time_to_end("stop-twice.sw", &short, &[], &[0, 5]));
    }
    assert!(
        took.last().is_some_and(|took| *took >= Some(whole)),
        "{took:?}"
    );

    let long = stopping("Duration.ofSeconds 600");
    let took = time_to_end("stop-thrice.sw", &long, &[], &[0, 5, 400]);
    assert!(took.is_some(), "the later signal was lost");
}

/// `run --profile` prints its report on standard error when a signal ends
/// it. With the program in the middle of a text there that nobody reads, the
/// report can't be written, and a second signal ends the run all the same
/// (SW-9048: nothing but SIGKILL did); without one the run ends in ten
/// seconds.
#[cfg(unix)]
#[test]
fn a_profiled_run_ends_though_nobody_reads_its_errors() {
    let source = "import Std (IO, Text)\n\n\
         def main(): {IO} () :=\n  \
           IO.printError \"started\"\n  \
           IO.printError (Text.repeat \"b\" 2000000)\n";
    let took = time_to_end("profile-unread.sw", source, &["--profile"], &[500, 1000]);
    assert!(took.is_some(), "still running after a minute");
}

#[cfg(unix)]
#[test]
fn sigterm_keeps_the_output_so_far_native() {
    if cfg!(feature = "native") {
        a_signal_keeps_the_output_so_far(&["--native"], nix::sys::signal::Signal::SIGTERM);
    }
}

#[cfg(unix)]
#[test]
fn sigterm_keeps_the_output_so_far_machine() {
    a_signal_keeps_the_output_so_far(&["--machine"], nix::sys::signal::Signal::SIGTERM);
}

/// Under `--js` the program runs in a worker thread of Node's that never
/// yields while it loops, and the signal arrives in the main thread: the
/// lines not yet written are kept where both threads reach them (SW-7960).
/// Only `SIGTERM`: this process doesn't pass a `SIGINT` sent to it alone on
/// to Node (`node_wait`), which gets the terminal's own.
#[cfg(unix)]
#[test]
fn sigterm_keeps_the_output_so_far_js() {
    a_signal_keeps_the_output_so_far(&["--js"], nix::sys::signal::Signal::SIGTERM);
}

#[cfg(unix)]
#[test]
fn sigint_keeps_the_output_so_far_native() {
    if cfg!(feature = "native") {
        a_signal_keeps_the_output_so_far(&["--native"], nix::sys::signal::Signal::SIGINT);
    }
}

#[cfg(unix)]
#[test]
fn sigint_keeps_the_output_so_far_machine() {
    a_signal_keeps_the_output_so_far(&["--machine"], nix::sys::signal::Signal::SIGINT);
}

/// Prints a line, reads a number from standard input (3 in the tests, so
/// the count isn't known when compiling), then gives `Text.repeat "ab"`,
/// held as a function value, a count of two to the seventieth: no runner
/// can make the text, and each says so once it has printed what came
/// before. Shared with `build.rs`, for the same program built.
pub(crate) const REPEATS_PAST_MEMORY: &str = "import Std (IO, List, Nat, Text)\n\n\
     def main(): {IO} () :=\n  \
       IO.print \"first line\"\n  \
       let n := match IO.readLine() with\n    \
         | Some line => line.toNat.getOr 0\n    \
         | None => 0\n  \
       let slow := Text.repeat \"ab\"\n  \
       let small := [1].map slow\n  \
       IO.print (Nat.toText (small.map .length).sum)\n  \
       let big := [Nat.pow 2 (n + 67)].map slow\n  \
       IO.print (Nat.toText (big.map .length).sum)\n";

/// SW-8052: a native given a count past any memory through a function
/// value ends native code's run as the machine's, out of resources with the
/// lines before it printed and the same exit status. (On an arm64 Mac the
/// run died of `SIGSEGV` with nothing printed: the apply stub released as
/// many values as a word of stack it never set said.)
#[test]
fn a_repeat_past_memory_ends_native_code_as_it_ends_the_machine() {
    if !cfg!(feature = "native") {
        return;
    }
    let path = source_file("repeats-past-memory.sw", REPEATS_PAST_MEMORY);
    let ran = |flag: &str| {
        let mut command = common::cli_with("run", &[flag]);
        command.args(["--cache-dir", CACHE]).arg(&path);
        let mut child = spawn(
            command
                .stdin(Stdio::piped())
                .stdout(Stdio::piped())
                .stderr(Stdio::piped()),
        );
        let _ = child.stdin.take().unwrap().write_all(b"3\n");
        child.wait_with_output().expect("run stitchwort")
    };
    let (machine, native) = (ran("--machine"), ran("--native"));
    assert_eq!(stdout(&machine), "first line\n2\n", "{}", stderr(&machine));
    assert_eq!(machine.status.code(), Some(2));
    assert!(
        stderr(&machine).starts_with(
            "[E-RESOURCE] Error: ran out of resources: it needed a text of more characters than a \
             text can hold"
        ),
        "{}",
        stderr(&machine)
    );
    assert_eq!(stdout(&native), stdout(&machine), "{}", stderr(&native));
    assert_eq!(native.status.code(), machine.status.code(), "{native:?}");
    assert_eq!(stderr(&native), stderr(&machine));
}

/// SW-5130: native code is kept in the cache directory (`native-code`,
/// `stitchwort_native::code_cache`), so a second run of an unchanged
/// program compiles none of it, and runs as the first did.
#[test]
fn a_second_native_run_compiles_nothing() {
    if !cfg!(feature = "native") {
        return;
    }
    let path = source_file(
        "native-cache.sw",
        "import Std (IO, List, Nat)\n\
         def square (n: Nat): Nat := n * n\n\
         def main () : {IO} () := IO.print (Nat.toText (List.sum ((List.range 0 10).map square)))\n",
    );
    // The code file is replaced whole by each run that compiles something,
    // without a lock, so a run of another test sharing [`CACHE`] can drop
    // this test's entries (SW-6499). This test has a directory of its own,
    // with its code file removed so that the first run is cold.
    let cache = concat!(env!("CARGO_TARGET_TMPDIR"), "/run-tests-cache-native-code");
    let _ = std::fs::remove_file(Path::new(cache).join("native-code"));
    let run_verbose = || {
        let output = common::cli_with("run", &["--native", "--verbose"])
            .args(["--cache-dir", cache])
            .arg(&path)
            .output()
            .expect("run stitchwort");
        assert!(output.status.success(), "{}", stderr(&output));
        (stdout(&output).to_string(), stderr(&output).to_string())
    };
    let (first, _) = run_verbose();
    let (second, notes) = run_verbose();
    assert_eq!((first.as_str(), second.as_str()), ("285\n", "285\n"));
    assert!(
        notes.contains("; 0 functions compiled, "),
        "the second run compiled something: {notes}"
    );
}

/// SW-7466: code whose entries and exits are rewritten (arm64,
/// `stitchwort_native::prologue`) and code left as Cranelift wrote it
/// are apart in the cache: switching compiles everything again, both are
/// then warm, and the program runs the same.
#[test]
fn native_code_with_and_without_the_rewrite_are_apart_in_the_cache() {
    if !cfg!(all(feature = "native", target_arch = "aarch64")) {
        return;
    }
    let path = source_file(
        "native-cache-pushes.sw",
        "import Std (IO, List, Nat)\n\
         def total: List Nat -> Nat\n  | [] => 0\n  | [x, ..xs] => x * x + total xs\n\
         def main () : {IO} () := IO.print (Nat.toText (total (List.range 0 10)))\n",
    );
    // A cache of its own, cold: see the test above.
    let cache = concat!(env!("CARGO_TARGET_TMPDIR"), "/run-tests-cache-pushes");
    let _ = std::fs::remove_file(Path::new(cache).join("native-code"));
    let warm = |pushes: &str| {
        let output = common::cli_with("run", &["--native", "--verbose"])
            .env("STITCHWORT_NATIVE_PUSHES", pushes)
            .args(["--cache-dir", cache])
            .arg(&path)
            .output()
            .expect("run stitchwort");
        assert!(output.status.success(), "{}", stderr(&output));
        assert_eq!(stdout(&output), "285\n", "pushes: {pushes}");
        let notes = stderr(&output).to_string();
        assert!(notes.contains(" from the cache"), "{notes}");
        if notes.contains("; 0 functions compiled, ") {
            return true;
        }
        assert!(notes.contains(" compiled, 0 from the cache"), "{notes}");
        false
    };
    assert!(!warm("0") && warm("0"), "rewritten");
    assert!(!warm("1") && warm("1"), "as Cranelift wrote it");
    assert!(warm("0"), "rewritten again");
}

/// A program that spends a few tenths of a second in `Prof.spin`.
const SPIN: &str = "namespace Prof\n\
    def step (n: Nat) (acc: Nat): Nat := (acc * 31 + n) % 1000003\n\
    def spin: Nat -> Nat -> Nat\n  | 0, acc => acc\n  | Succ n, acc => spin n (step n acc)\n\
    def main(): {IO} () := IO.print \"${spin 30000000 7}\"\n";

/// SW-6595: `run --profile` builds the program natively and samples it with
/// samply, then prints each definition's self and total time. Skipped where
/// samply isn't on the PATH (the dev shell has it).
#[test]
fn profile_samples_native_code_by_definition() {
    let on_path = std::env::var_os("PATH")
        .is_some_and(|p| std::env::split_paths(&p).any(|d| d.join("samply").is_file()));
    if !cfg!(feature = "native") || !on_path {
        eprintln!("skipped: no samply on the PATH");
        return;
    }
    // samply refuses to record when perf events are restricted.
    if let Some(level) = std::fs::read_to_string("/proc/sys/kernel/perf_event_paranoid")
        .ok()
        .and_then(|text| text.trim().parse::<i32>().ok())
        .filter(|level| *level > 1)
    {
        eprintln!("skipped: samply needs perf_event_paranoid of 1 or lower, it is {level}");
        return;
    }
    let path = source_file("profile-native.sw", SPIN);
    let output = common::cli_plain("run")
        .args(["--cache-dir", CACHE, "--profile"])
        .arg(&path)
        .stdin(Stdio::null())
        .output()
        .expect("run stitchwort");
    let err = stderr(&output);
    assert!(output.status.success(), "{err}");
    assert_eq!(stdout(&output), "602984\n");
    assert!(
        err.contains("(native code, sampled by samply)")
            && err.contains("  self %    self s   total %   total s  definition\n"),
        "{err}"
    );
    assert!(
        err.lines().any(|line| line.ends_with("  Prof.spin")),
        "no row for Prof.spin:\n{err}"
    );
}

/// SW-7270: a hot body past 128 registers (a long list literal) keeps them
/// in a heap array, several times slower, which `--profile` notes with its
/// size; a program of small bodies gets no note.
#[test]
fn profile_notes_a_hot_body_on_the_heap_register_array() {
    let on_path = std::env::var_os("PATH")
        .is_some_and(|p| std::env::split_paths(&p).any(|d| d.join("samply").is_file()));
    if !cfg!(feature = "native") || !on_path {
        eprintln!("skipped: no samply on the PATH");
        return;
    }
    if let Some(level) = std::fs::read_to_string("/proc/sys/kernel/perf_event_paranoid")
        .ok()
        .and_then(|text| text.trim().parse::<i32>().ok())
        .filter(|level| *level > 1)
    {
        eprintln!("skipped: samply needs perf_event_paranoid of 1 or lower, it is {level}");
        return;
    }
    let items = (0..300)
        .map(|i| format!("step k {i}"))
        .collect::<Vec<_>>()
        .join(", ");
    let big = format!(
        "namespace Wide\n\nimport Std (List, Nat)\n\n\
         def step (k: Nat) (x: Nat): Nat := (x * 7 + k) % 1000\n\n\
         def table (k: Nat): List Nat := [{items}]\n\n\
         def spin: Nat -> Nat -> Nat\n  | 0, acc => acc\n  | Succ n, acc => spin n (acc + (table n).length)\n\n\
         def main(): {{IO}} () := IO.print \"${{spin 20000 0}}\"\n"
    );
    let profile = |name: &str, source: &str| {
        let path = source_file(name, source);
        let output = common::cli_plain("run")
            .args(["--cache-dir", CACHE, "--profile"])
            .arg(&path)
            .stdin(Stdio::null())
            .output()
            .expect("run stitchwort");
        assert!(output.status.success(), "{}", stderr(&output));
        (stdout(&output).to_string(), stderr(&output).to_string())
    };
    let (out, err) = profile("profile-wide.sw", &big);
    assert_eq!(out, "6000000\n");
    assert!(
        err.contains("keeps registers in a heap array")
            && err.contains("  self %  registers  instructions  definition\n")
            && err.lines().any(|l| l.ends_with("  Wide.table")
                && l.contains("%")
                && l.split_whitespace()
                    .nth(1)
                    .is_some_and(|r| r.parse::<u32>().is_ok_and(|r| r > 128))),
        "no note on Wide.table:\n{err}"
    );
    let (_, err) = profile("profile-small.sw", SPIN);
    assert!(!err.contains("heap array"), "{err}");
}

/// `run --machine --profile` profiles on the machine, with each
/// definition's calls counted.
#[test]
fn machine_profile_counts_calls() {
    let path = source_file("profile-machine.sw", &SPIN.replace("30000000", "1000"));
    let output = common::cli_plain("run")
        .args(["--cache-dir", CACHE, "--machine", "--profile"])
        .arg(&path)
        .stdin(Stdio::null())
        .output()
        .expect("run stitchwort");
    let err = stderr(&output);
    assert!(output.status.success(), "{err}");
    assert!(
        err.contains("  self %    self s   total %   total s          calls  definition\n"),
        "{err}"
    );
    assert!(
        err.lines().any(|line| line.contains(" 1,001  Prof.spin")),
        "no row of 1,001 calls for Prof.spin:\n{err}"
    );
}

/// `run --machine --profile` ends with the run's array copies and the
/// definitions that made them (SW-6631): `Copying.sharing` sets a changed
/// array while keeping the old one, 40 copies of 500 elements; a run that
/// copies nothing says "none".
#[test]
fn machine_profile_counts_array_copies() {
    let copying = "namespace Copying\n\nimport Std (Array)\n\n\
        def sharing: (n: Nat) → (array: Array Nat) → Nat → Nat\n  \
        | Zero, array, acc => acc\n  \
        | Succ k, array, acc =>\n    \
        let changed := array.set k 1\n    \
        sharing k array (acc + changed.getOr k 0)\n\n\
        def main(): {IO} () := IO.print \"${sharing 40 (Array.replicate (count := 500) 0) 0}\"\n";
    let path = source_file("profile-copies.sw", copying);
    let output = common::cli_plain("run")
        .args(["--cache-dir", CACHE, "--machine", "--profile"])
        .arg(&path)
        .stdin(Stdio::null())
        .output()
        .expect("run stitchwort");
    let err = stderr(&output);
    assert!(output.status.success(), "{err}");
    assert!(
        err.contains("array copies: 40 (20,000 elements in all, the largest 500)\n"),
        "{err}"
    );
    assert!(
        err.contains("  `Copying.sharing`: 40 copies, 20,000 elements\n"),
        "{err}"
    );
    let path = source_file("profile-machine.sw", &SPIN.replace("30000000", "10"));
    let output = common::cli_plain("run")
        .args(["--cache-dir", CACHE, "--machine", "--profile"])
        .arg(&path)
        .stdin(Stdio::null())
        .output()
        .expect("run stitchwort");
    assert!(
        stderr(&output).ends_with("array copies: none\n"),
        "{}",
        stderr(&output)
    );
}

/// Runs `source` on the machine with `--profile` and returns stdout and
/// stderr, which ends with the array copies line.
fn profile_copies(name: &str, source: &str) -> String {
    let path = source_file(name, source);
    let output = common::cli_plain("run")
        .args(["--cache-dir", CACHE, "--machine", "--profile"])
        .arg(&path)
        .stdin(Stdio::null())
        .output()
        .expect("run stitchwort");
    assert!(output.status.success(), "{}", stderr(&output));
    format!("{}{}", stdout(&output), stderr(&output))
}

const HIDE: &str = "def hide: Nat → Nat\n  | 0 => 0\n  | Succ n => Succ (hide n)\n\n";

/// SW-7313: `State.run`'s `modify` clause makes the new state before
/// resuming, so the state kept by the handler is changed in place even
/// under a `Fail.toResult` outside it (3,000 copies before).
#[test]
fn state_modify_keeps_the_state_in_place_under_fail() {
    let source = format!(
        "namespace Pm\n\nimport Std (Array, Fail, Nat, State)\n\n{HIDE}\
        def pushes (limit: Nat): Nat → {{State (Array Nat), Fail}} Nat\n  \
        | 0 => 0\n  \
        | Succ n =>\n    \
        State.modify (s => s.push n)\n    \
        if n > limit then Fail.fail \"limit\" else pushes limit n\n\n\
        def main(): {{IO}} () :=\n  \
        let n := hide 3000\n  \
        let r := Fail.toResult (() => State.run (Array.replicate 1 0) (() => pushes n n))\n  \
        IO.print \"size ${{r.map (p => p.fst.size)}}\"\n"
    );
    let out = profile_copies("modify-in-place.sw", &source);
    assert!(out.contains("size Ok 3001"), "{out}");
    // Lines about handler removal follow it.
    assert!(out.contains("\narray copies: none\n"), "{out}");
}

/// SW-9254: what was read of the state is given to the match's function
/// beside the state itself. That function only reads it, in one arm, and its
/// caller used to hold it until the function returned, so the array was
/// copied by every arm that changes it: also by one that doesn't mention what
/// was read (`Succ`), and by one done with it (`Zero`). The same for a part of
/// the state (`readPart`), and for a function called with a value twice.
#[test]
fn a_change_after_the_last_use_of_what_was_read_copies_nothing() {
    let source = |arguments: usize| {
        format!(
            "namespace Held\n\nimport Std (Array, IO, Nat, State)\n\n{HIDE}\
            type Game = {{ cells: Array Nat, turn: Nat }}\n\n\
            def write (n: Nat): {{State Game}} () :=\n  \
            State.modify (g => {{ g | cells = g.cells.set 1 (g.turn + n) }})\n\n\
            def readWhole (k: Nat): {{State Game}} () :=\n  \
            let old := State.get ()\n  \
            match k with\n    \
            | Zero =>\n      \
            write (old.cells.getOr 1 0 + old.turn)\n      \
            write 2\n    \
            | Succ _ => write 6\n\n\
            def readPart (k: Nat): {{State Game}} () :=\n  \
            let old := (State.get ()).cells\n  \
            match k with\n    \
            | Zero =>\n      \
            write (old.getOr 1 0)\n      \
            write 7\n    \
            | Succ _ => write 6\n\n\
            def pick (old: Game) (now: Game): (k: Nat) → Game\n  \
            | Zero =>\n    \
            let first := old.cells.getOr 1 0\n    \
            {{ now | cells = now.cells.set 1 (first + 1) }}\n  \
            | Succ k => pick old now k\n\n\
            def main(): {{IO}} () :=\n  \
            let k := hide {arguments}\n  \
            let start: Game := {{ cells = Array.replicate (100 + k) 0, turn = 3 }}\n  \
            let (a, _) := State.run start (() => readWhole k)\n  \
            let (b, _) := State.run a (() => readPart k)\n  \
            let c := pick b b k\n  \
            IO.print \"last ${{c.cells.getOr 1 0}}\"\n"
        )
    };
    for (k, last) in [(0, 11), (1, 10)] {
        let out = profile_copies(&format!("held-{k}.sw"), &source(k));
        assert!(out.contains(&format!("last {last}\n")), "{out}");
        assert!(out.contains("\narray copies: none\n"), "{out}");
    }
}

/// SW-9255: `drain`, its matches and the continuations between them are each
/// small and none calls itself, so a call with a literal was inlined, and the
/// next one in it, once for each number down to 0: a program 6,000 turns long
/// that handler removal then took hours over.
#[test]
fn a_loop_counting_a_literal_down_is_not_unrolled() {
    let source = "namespace Drain\n\nimport Std (IO, Nat, Option, State)\n\n\
        @[tailrec]\n\
        def drain (limit: Nat): (fuel: Nat) → {State Nat} Nat\n  \
        | Zero => 0\n  \
        | Succ fuel =>\n    \
        let now := State.get ()\n    \
        if limit ≤ now then limit\n    \
        else\n      \
        match (if now == 7 then None else Some now) with\n        \
        | Some n =>\n          \
        State.put (n + 1)\n          \
        drain limit fuel\n        \
        | None =>\n          \
        State.put 8\n          \
        drain limit fuel\n\n\
        def main(): {IO} () :=\n  \
        let (after, n) := State.run 0 (() => drain 1000000 2000)\n  \
        IO.print \"${after} ${n}\"\n";
    let out = profile_copies("drain-literal.sw", source);
    assert!(out.contains("2000 0\n"), "{out}");
    let line = (out.lines())
        .find_map(|line| line.strip_prefix("handler removal: "))
        .unwrap_or_else(|| panic!("no line on handler removal: {out}"));
    let twins: usize =
        (line.split(' ').next().unwrap().parse()).unwrap_or_else(|_| panic!("{line}"));
    assert!((1..20).contains(&twins), "{line}");
}

/// SW-7314: at `main`'s `{IO}` row the runner moves the continuation out
/// of a unique `Call` node, so a local array kept across an operation is
/// pushed to in place (1,999 copies in 2,000 turns before).
#[test]
fn a_local_array_kept_across_an_io_operation_is_not_copied() {
    let source = format!(
        "namespace Pk\n\nimport Std (Array, Nat)\n\n{HIDE}\
        def printLoop (acc: Array Nat): Nat → {{IO}} Nat\n  \
        | 0 => acc.size\n  \
        | Succ n =>\n    \
        let acc2 := acc.push n\n    \
        IO.print \"\"\n    \
        printLoop acc2 n\n\n\
        def main(): {{IO}} () :=\n  \
        let r := printLoop (Array.replicate 1 0) (hide 2000)\n  \
        IO.print \"size ${{r}}\"\n"
    );
    let out = profile_copies("io-local-array.sw", &source);
    assert!(out.contains("size 2001"), "{out}");
    assert!(out.ends_with("array copies: none\n"), "{out}");
}

/// A continuation resumed twice still copies what it captured: the second
/// run sees the array as it was at the operation.
#[test]
fn a_resumption_run_twice_copies_its_captured_array() {
    let source = format!(
        "namespace Pm2\n\nimport Std (Array, Bool, Nat)\n\n{HIDE}\
        ability Pick where\n  pick: () → {{Pick}} Bool\n\n\
        def Pick.count (prog: () → {{Pick | e}} Nat): {{e}} Nat :=\n  \
        handle prog() with\n    \
        | return x => x\n    \
        | Pick.pick (), k => k True + k False\n\n\
        def body (acc: Array Nat): {{Pick}} Nat :=\n  \
        let b := Pick.pick ()\n  \
        let acc2 := acc.push (if b then 1 else 2)\n  \
        acc2.size + acc2.getOr 1 0\n\n\
        def main(): {{IO}} () :=\n  \
        IO.print \"multi ${{Pick.count (() => body (Array.replicate (hide 3) 0))}}\"\n"
    );
    let out = profile_copies("multishot-copies.sw", &source);
    assert!(out.contains("multi 8"), "{out}");
    assert!(out.contains("array copies: 2 "), "{out}");
}

/// SW-2023: `run --profile` hints a function called many times on the same
/// first argument: `Rules.lookup` rebuilds a `Map` from the same `Rules` on
/// every call. `walk`'s first argument is also fixed, but its calls are
/// nearly all of itself, so it gets no hint. Without `samply`, `--profile`
/// profiles on the machine, whose exact calls and distinct first arguments
/// give the hint.
#[test]
fn profile_hints_a_function_called_on_few_distinct_first_arguments() {
    let source = "import Std (IO, List, Map, Nat)\n\n\
        type Rules = { entries: List (Nat, Nat) }\n\n\
        def Rules.lookup (rules: Rules) (n: Nat): Nat :=\n  \
        let table := Map.fromList rules.entries\n  \
        table.getOr n 0\n\n\
        def walk (rules: Rules) (n: Nat) (acc: Nat): Nat :=\n  \
        match n with\n    \
        | 0 => acc\n    \
        | Succ k => walk rules k (acc + rules.lookup n)\n\n\
        def main(): {IO} () :=\n  \
        let rules := { entries = [(1, 10), (2, 20), (3, 30)] }\n  \
        IO.print \"${walk rules 1200 0}\"\n";
    let path = source_file("profile-hint.sw", source);
    let empty = TempFolder::new("stitchwort-no-samply");
    let output = common::cli_plain("run")
        .args(["--cache-dir", CACHE, "--profile"])
        .arg(&path)
        .env("PATH", &empty)
        .stdin(Stdio::null())
        .output()
        .expect("run stitchwort");
    let err = stderr(&output);
    assert!(output.status.success(), "{err}");
    assert_eq!(stdout(&output), "60\n");
    assert!(
        err.contains("compute once: `Main.Rules.lookup`: 1,200 calls on 1 value; compute it once"),
        "no compute-once hint for Main.Rules.lookup:\n{err}"
    );
    assert!(
        !err.contains("compute once: `Main.walk`"),
        "recursive helper got a compute-once hint:\n{err}"
    );
    assert!(
        !err.contains("compute once: `Std."),
        "library function got a compute-once hint:\n{err}"
    );
}

/// SW-6607: a local definition that uses a `let` of its owner's body runs
/// with the value the owner computed. Each of the example's six
/// definitions run builds its 200-element table once, so `List.map` is
/// called 6 × 202 times; computing the `let` again in each call was 181,800
/// for the first four, and 61,610 for all six with the twins of SW-6607
/// alone (SW-6625: one in a `match`'s alternative, and mutually recursive
/// ones).
#[test]
fn machine_profile_counts_a_let_once() {
    let path = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../examples/accept/local-def-let-once.sw"
    );
    let output = common::cli_plain("run")
        .args(["--cache-dir", CACHE, "--machine", "--profile"])
        .arg(path)
        .stdin(Stdio::null())
        .output()
        .expect("run stitchwort");
    let err = stderr(&output);
    assert!(output.status.success(), "{err}");
    assert_eq!(stdout(&output), "2646700 20100 79600 29800 79604 10000\n");
    assert!(
        err.lines()
            .any(|line| line.ends_with(" 1,212  Std.List.map")),
        "no row of 1,212 calls for Std.List.map:\n{err}"
    );
}

/// SW-6612: a function bound to `Function.memoiseOn keys slow` runs `slow`
/// once per key, not once per call: 100 calls on 5 keys of 50 steps each are
/// 250 element calls of the `map` in `slow` (5,000 without the table).
/// Since stage 1b (SW-6662) `slow` is inlined into the memo table's builder,
/// so its lambda has no profile row of its own; the `Std.List.map` row is
/// 250 (`slow`, 5 keys of 50) + 100 (`total`'s map) + 12 (building the
/// table), against 5,100 + 12 without memoising.
#[test]
fn memoise_once_calls_f_once_per_key() {
    let path = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../examples/accept/memoise-once.sw"
    );
    let output = common::cli_plain("run")
        .args(["--cache-dir", CACHE, "--machine", "--profile"])
        .arg(path)
        .stdin(Stdio::null())
        .output()
        .expect("run stitchwort");
    let err = stderr(&output);
    assert!(output.status.success(), "{err}");
    assert_eq!(stdout(&output), "132500\n");
    assert!(
        err.lines().any(|line| line.ends_with(" 362  Std.List.map")),
        "no row of 362 calls for Std.List.map:\n{err}"
    );
}

/// SW-6607: a `@[tailrec]` local definition that uses a `let` of its
/// owner, called from outside the owner (where its own body computes the
/// `let`), still loops on every runtime: its recursive calls stay its own.
#[test]
fn tailrec_local_def_with_a_let_loops_from_outside() {
    let path = source_file(
        "tailrec-let-outside.sw",
        "def walked (n: Nat): Nat :=\n  \
           let step := (0 ..< 3).map (i => i + n % 2) |> .sum\n  \
           @[tailrec]\n  \
           def go: Nat → Nat → Nat\n    \
             | 0, acc => acc\n    \
             | Succ k, acc => go k (acc + step)\n  \
           go n 0\n\n\
         def outside (n: Nat): Nat := walked.go n n 0\n\n\
         def main(): {IO} () := IO.print \"${walked 300000} ${outside 300001}\"\n",
    );
    for runtime in [&["--machine"][..], &[], &["--js"]] {
        let output = common::cli_with("run", runtime)
            .args(["--cache-dir", CACHE])
            .arg(&path)
            .stdin(Stdio::null())
            .output()
            .expect("run stitchwort");
        assert!(output.status.success(), "{runtime:?}: {}", stderr(&output));
        assert_eq!(stdout(&output), "900000 1800006\n", "{runtime:?}");
    }
}

/// SW-6625: the same, recursing through a `match`: its run twin calls the
/// `match`'s helper, which calls `go`, where the loop is, so the twin isn't
/// a loop of its own (JavaScript refused to build it as one).
#[test]
fn tailrec_local_def_with_a_let_loops_through_a_match() {
    let path = source_file(
        "tailrec-let-match.sw",
        "def walked (n: Nat): Nat :=\n  \
           let step := (0 ..< 3).map (i => i + n % 2) |> .sum\n  \
           @[tailrec]\n  \
           def go: Nat → Nat → Nat\n    \
             | 0, acc => acc\n    \
             | Succ k, acc =>\n      \
               match k % 2 with\n        \
                 | 0 => go k (acc + step)\n        \
                 | _ => go k (acc + step + 1)\n  \
           go n 0\n\n\
         def outside (n: Nat): Nat := walked.go n n 0\n\n\
         def main(): {IO} () := IO.print \"${walked 300000} ${outside 300001}\"\n",
    );
    for runtime in [&["--machine"][..], &[], &["--js"]] {
        let output = common::cli_with("run", runtime)
            .args(["--cache-dir", CACHE])
            .arg(&path)
            .stdin(Stdio::null())
            .output()
            .expect("run stitchwort");
        assert!(output.status.success(), "{runtime:?}: {}", stderr(&output));
        assert_eq!(stdout(&output), "1050000 1950006\n", "{runtime:?}");
    }
}

/// Without samply, `run --profile` says so and profiles on the machine.
#[test]
fn profile_without_samply_falls_back_to_the_machine() {
    let path = source_file("profile-fallback.sw", &SPIN.replace("30000000", "10"));
    let empty = TempFolder::new("stitchwort-no-samply");
    let output = common::cli_plain("run")
        .args(["--cache-dir", CACHE, "--profile"])
        .arg(&path)
        .env("PATH", &empty)
        .stdin(Stdio::null())
        .output()
        .expect("run stitchwort");
    let err = stderr(&output);
    assert!(output.status.success(), "{err}");
    assert!(
        err.starts_with(
            "warning: profiling on the machine, not native code: `samply` isn't on the PATH"
        ),
        "{err}"
    );
    assert!(err.contains("calls  definition\n"), "{err}");
}

/// What `stitchwort run` of `source` says on standard error, with `flags` and
/// a native stack of `frames` frames at most.
fn said(name: &str, source: &str, flags: &[&str], frames: Option<&str>) -> String {
    let path = source_file(name, source);
    let mut command = common::cli("run");
    command
        .args(["--cache-dir", CACHE])
        .args(flags)
        .arg(&path)
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    if let Some(frames) = frames {
        command.env("STITCHWORT_NATIVE_FRAMES", frames);
    }
    let output = spawn(&mut command).wait_with_output().expect("run");
    String::from_utf8_lossy(&output.stderr).into_owned()
}

/// The array copy note and the profile's copy section name the function that
/// was written, not the optimiser's copy of it (here `bump[cells]`).
#[test]
fn array_copies_are_charged_to_the_name_that_was_written() {
    let source = "namespace Probe\n\nimport Std (Array)\n\n\
        def bump (keep: Array Nat) (xs: List Nat): List Nat :=\n  \
          match xs with\n    \
            | [] => []\n    \
            | [_, ..rest] =>\n      \
              let changed := keep.set 0 1\n      \
              [changed.size + keep.size, ..bump keep rest]\n\n\
        def build (n: Nat): List Nat :=\n  \
          match n with\n    \
            | 0 => []\n    \
            | Succ k => [n, ..build k]\n\n\
        def main(): {IO} () :=\n  \
          let kept := Array.replicate 2000 0\n  \
          IO.print \"${(bump kept (bump kept (build 2000))).length}\"\n";
    let note = said("copies.sw", source, &[], None);
    assert!(note.contains("copied in `Probe.bump` ("), "{note}");
    let profile = said("copies.sw", source, &["--machine", "--profile"], None);
    assert!(profile.contains("\n  `Probe.bump`: "), "{profile}");
}

/// The depth note names the functions that were written, not the twin that
/// adds up a sum (`count[sum]`) or the step of a `decreasing` definition
/// (`down.%step`).
#[test]
fn the_depth_note_names_functions_as_written() {
    let count = "namespace Probe\n\n\
        type Tree = | Leaf | Node (l: Tree) (r: Tree)\n\n\
        def spine (n: Nat) (t: Tree): Tree :=\n  \
          match n with\n    \
            | 0 => t\n    \
            | Succ k => spine k (Node t Leaf)\n\n\
        def count (t: Tree): Nat :=\n  \
          match t with\n    \
            | Leaf => 1\n    \
            | Node l r =>\n      \
              let a := count l\n      \
              count r + a * 2\n\n\
        def main(): {IO} () := IO.print \"${count (spine 100000 Leaf)}\"\n";
    let note = said("count.sw", count, &[], Some("1000"));
    assert!(note.contains("`Probe.count` (999 frames"), "{note}");
    let down = "namespace Probe\n\n\
        def down (n: Nat): Nat\n  \
          decreasing n\n:=\n  \
          if h: n == 0 then 0 else down (n - 1) + down (n / 2) * 2\n\n\
        def main(): {IO} () := IO.print \"${down 100000}\"\n";
    let note = said("down.sw", down, &[], Some("1000"));
    assert!(note.contains("`Probe.down` (999 frames"), "{note}");
}
