//! `STITCHWORT_TRACE_HOST`: a line on standard error for each operation the
//! host performs, the same on each runner that has it, with no contents in
//! any; and nothing at all when it isn't set (SW-8111).

use std::path::Path;
use std::process::{Command, Output};

use super::build::{CACHE, have_cc, run_with_input, runtime_library, text, work_dir};

/// Sends a password down a connection to itself, reads a variable and a
/// file, and says things of its own on standard error.
const PROGRAM: &str = r#"import Std (Bytes, Host, IO, Text)

def password: Text := "s3cret-w0rd"

def connected (listener port: Host.Wire): {IO} () :=
  let caller := IO.host ("net.connect", Host.Wire.Items [Host.Wire.Words "127.0.0.1", port, Host.Wire.Number 5000])
  let socket := IO.host ("net.accept", listener)
  let body := Host.Wire.Items [Host.Wire.Bytes password.utf8]
  let _ := IO.host ("net.send", Host.Wire.Items [caller, body, Host.Wire.Number 5000])
  match IO.host ("net.receive", Host.Wire.Items [socket, Host.Wire.Number 5000]) with
    | Host.Wire.Bytes got => IO.print "the password arrived: ${got == password.utf8}"
    | _ => IO.print "nothing arrived"

def main(): {IO} () :=
  IO.printError "the program's own words"
  let line := IO.readLine ()
  IO.write "read ${line}\n"
  let token := IO.host ("env.get", Host.Wire.Words "TRACED_TOKEN")
  IO.print "a token: ${token.asText.isSome}"
  let _ := IO.host ("file.write", Host.Wire.Items [Host.Wire.Words "kept.txt", Host.Wire.Words password])
  let _ := IO.host ("file.read", Host.Wire.Words "missing.txt")
  let _ := IO.host ("wire.echo", Host.Wire.Words password)
  match IO.host ("net.listen", Host.Wire.Items [Host.Wire.Number 0, Host.Wire.Number 0]) with
    | Host.Wire.Items [listener, port] => connected listener port
    | _ => IO.print "not listening"
"#;

const SAYS: &str = "read Some \"typed-s3cret\"\na token: True\nthe password arrived: True\n";

const OWN_WORDS: &str = "the program's own words\n";

/// Standard error with the trace on, but for the port the system picked.
const TRACE: &str = r#"the program's own words
[host] printError(23 characters) => nothing
[host] readLine() started
[host] readLine() => 12 characters
[host] write(25 characters) => nothing
[host] env.get(variable "TRACED_TOKEN") => 11 characters
[host] print(13 characters) => nothing
[host] file.write(path "kept.txt", 11 characters) => [a number]
[host] file.read(path "missing.txt") => error NotFound
[host] wire.echo(11 characters) => 11 characters
[host] net.listen(host "127.0.0.1", port 0) => [a number, a number]
[host] net.connect(host "127.0.0.1", port PORT, a number) started
[host] net.connect(host "127.0.0.1", port PORT, a number) => a number
[host] net.accept(a number) started
[host] net.accept(a number) => a number
[host] net.send([a number, 1 item, a number]) started
[host] net.send([a number, 1 item, a number]) => a number
[host] net.receive([a number, a number]) started
[host] net.receive([a number, a number]) => 11 bytes
[host] print(26 characters) => nothing
"#;

/// Runs `command` with a line of input, the variable the program reads, and
/// the trace as `trace` says.
fn go(mut command: Command, trace: Option<&str>) -> Output {
    command.env("TRACED_TOKEN", "t0ken-value");
    match trace {
        Some(value) => command.env("STITCHWORT_TRACE_HOST", value),
        None => command.env_remove("STITCHWORT_TRACE_HOST"),
    };
    run_with_input(command, b"typed-s3cret\n")
}

/// The trace of `error`, its one picked port as `PORT`.
fn without_port(error: &str) -> String {
    let mut lines = String::new();
    for line in error.lines() {
        match line.split_once("port ") {
            Some((before, after)) if line.contains("net.connect") => {
                let rest = after.trim_start_matches(|c: char| c.is_ascii_digit());
                lines.push_str(&format!("{before}port PORT{rest}\n"));
            }
            _ => lines.push_str(&format!("{line}\n")),
        }
    }
    lines
}

fn check(how: &str, command: impl Fn() -> Command) {
    for off in [None, Some("0")] {
        let ran = go(command(), off);
        assert!(ran.status.success(), "{how}: {}", text(&ran.stderr));
        assert_eq!(text(&ran.stdout), SAYS, "{how}");
        assert_eq!(text(&ran.stderr), OWN_WORDS, "{how}");
    }
    let ran = go(command(), Some("1"));
    assert!(ran.status.success(), "{how}: {}", text(&ran.stderr));
    assert_eq!(text(&ran.stdout), SAYS, "{how}");
    let error = text(&ran.stderr);
    for secret in ["s3cret", "t0ken"] {
        assert!(!error.contains(secret), "{how}: {error}");
    }
    assert_eq!(without_port(&error), TRACE, "{how}");
}

fn sources(name: &str) -> std::path::PathBuf {
    let dir = work_dir(name);
    std::fs::write(dir.join("traced.sw"), PROGRAM).expect("write the source");
    dir
}

/// `stitchwort run FLAGS traced.sw` in `dir`.
fn run(dir: &Path, flags: &[&str]) -> Command {
    let mut command = crate::common::cli_with("run", flags);
    command
        .args(["--cache-dir", CACHE, "traced.sw"])
        .current_dir(dir)
        .env("STITCHWORT_RUNTIME", runtime_library());
    command
}

/// Builds the program in `dir` with `flags`, and the command that runs it.
fn built(dir: &Path, flags: &[&str]) -> impl Fn() -> Command {
    let mut command = crate::common::cli_with("build", flags);
    command
        .args(["--cache-dir", CACHE, "-o", "program", "traced.sw"])
        .current_dir(dir)
        .env("STITCHWORT_RUNTIME", runtime_library());
    let out = run_with_input(command, b"");
    assert!(out.status.success(), "{}", text(&out.stderr));
    let dir = dir.to_path_buf();
    move || {
        let mut command = Command::new(dir.join("program"));
        command.current_dir(&dir);
        command
    }
}

#[test]
fn host_calls_are_traced_on_the_machine() {
    let dir = sources("trace-machine");
    check("run --machine", || run(&dir, &["--machine"]));
}

#[test]
fn host_calls_are_traced_on_the_reference_runner() {
    let dir = sources("trace-reference");
    check("run --reference", || run(&dir, &["--reference"]));
}

#[test]
fn host_calls_are_traced_in_a_built_executable() {
    if !have_cc() {
        return;
    }
    let dir = sources("trace-build");
    check("build", built(&dir, &[]));
}

#[cfg(feature = "native")]
#[test]
fn host_calls_are_traced_in_native_code() {
    if !have_cc() {
        return;
    }
    let dir = sources("trace-native");
    check("run --native", || run(&dir, &["--native"]));
    check("build --native", built(&dir, &["--native"]));
}
