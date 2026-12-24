//! `Files` end to end (docs/proposals/file-io-and-text.md §2, §3, §6):
//! programs whose `main` uses the disk, run by the built command in a
//! temporary folder on each runner and compared with `Files.simulate`'s
//! disk; and the invariant that checking and testing a program never
//! performs its file operations, whatever it says.

use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};

use crate::common;

/// The check cache the runs here share, outside the folders the programs
/// see, so that a listing shows only what the test put there.
const CACHE: &str = concat!(env!("CARGO_TARGET_TMPDIR"), "/files-tests-cache");

/// A fresh, empty folder for one test.
fn work_dir(name: &str) -> PathBuf {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join("files-tests")
        .join(name);
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("make the test's folder");
    dir
}

fn text(bytes: &[u8]) -> String {
    String::from_utf8_lossy(bytes).into_owned()
}

/// `command`, in `dir`, with nothing on standard input.
fn output(mut command: Command, dir: &Path) -> Output {
    command
        .current_dir(dir)
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .output()
        .expect("start stitchwort")
}

/// `stitchwort run FLAGS source ARGS` in `dir`.
fn run(dir: &Path, flags: &[&str], source: &Path, args: &[&str]) -> Output {
    let mut command = common::cli_with("run", flags);
    command
        .args(["--cache-dir", CACHE])
        .arg(source)
        .arg("--")
        .args(args);
    output(command, dir)
}

/// A small generator of pseudo-random numbers (xorshift), so each script is
/// the same on every run.
struct Seeded(u64);

impl Seeded {
    fn below(&mut self, n: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 % n as u64) as usize
    }
}

/// The paths a script touches, as Stitchwort expressions, each with whether
/// a script may write to it: missing ones, a folder, a file in it, a path
/// through a file, the starting folder; paths built by hand with parts that
/// hold `/` or are `""` or `.`, which both sides read through
/// `Path.normal`; and paths with `..`, which the host follows and the
/// pretend disk refuses, so they are only read, and their replies aren't
/// compared.
const PATHS: &[(&str, bool)] = &[
    ("\"a.txt\".toPath", true),
    ("\"b\".toPath", true),
    ("\"d\".toPath", true),
    ("\"d/x.txt\".toPath", true),
    ("\"d/y\".toPath", true),
    ("\"a.txt/z\".toPath", true),
    ("\"e/f\".toPath", true),
    ("\".\".toPath", true),
    ("{ parts = [\"d/y\"], absolute = False }", true),
    (
        "{ parts = [\"d\", \"\", \".\", \"z\"], absolute = False }",
        true,
    ),
    ("{ parts = [\".\"], absolute = False }", true),
    ("{ parts = [\"\", \"b\"], absolute = False }", true),
    ("\"..\".toPath", false),
    ("\"d/../d/x.txt\".toPath", false),
];

/// What the pretend disk says of a path with `..`.
const NO_CLIMBING: &str = "the pretend disk has no `..`";

/// What the folder holds before a script, as `Disk.fromList` and as files.
const START: &[(&str, &str)] = &[("d/x.txt", "x"), ("d/k/n", "")];

/// A script of `length` operations from `seed`: the lines of a `{Files}`
/// function that performs them and describes each reply as text.
fn script(seed: u64, length: usize) -> String {
    let mut random = Seeded(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1);
    let texts = ["", "one", "é → ∀", "two\nlines\n"];
    let mut lines = Vec::new();
    for i in 0..length {
        let path = random.below(PATHS.len());
        let writable = PATHS[path].1;
        let call = match random.below(4) {
            0 => format!("describe (Files.read p{path}) (t => t)"),
            1 if writable => {
                let t = texts[random.below(texts.len())].replace('\n', "\\n");
                format!("describe (Files.write (p{path}, \"{t}\")) (u => \"\")")
            }
            1 | 2 => format!("describe (Files.list p{path}) entries"),
            _ => format!("describe (Files.info p{path}) info"),
        };
        lines.push(format!("  let r{i} := \"${{p{path}}}: \" ++ {call}"));
    }
    let names: Vec<String> = (0..length).map(|i| format!("r{i}")).collect();
    lines.push(format!("  [{}]", names.join(", ")));
    lines.join("\n")
}

/// A program that runs [`script`] on the real disk, or, with the argument
/// `model`, on `Files.simulate`'s disk holding [`START`].
fn conformance_program(seed: u64, length: usize) -> String {
    let start: Vec<String> = START
        .iter()
        .map(|(path, contents)| format!("(\"{path}\".toPath, \"{contents}\")"))
        .collect();
    format!(
        r#"import Std (Disk, Entry, FileError, FileInfo, FileKind, Files, IO, List, Nat, Pair, Path, Result, Text)
import Std.FileKind (File, Folder, Other)

def kindName: (kind: FileKind) → Text
  | File => "file"
  | Folder => "folder"
  | Other => "other"

def entries (es: List Entry): Text := es.map (e => "${{e.name}} ${{kindName e.kind}}") |> .joinWith ", "

def info (i: FileInfo): Text := "${{kindName i.kind}} ${{i.size}}"

def describe (result: Result a FileError) (show: a → Text): Text := match result with
  | Ok x => "ok ${{show x}}"
  | Err error => "error ${{error}}"

{}

def script(): {{Files}} (List Text) :=
{}

def start: Disk := Disk.fromList [{}]

def main(): {{IO}} () :=
  let lines := if IO.args() == ["model"] then (Files.simulate start script).snd else Files.onDisk script
  lines.forEach IO.print
"#,
        PATHS
            .iter()
            .enumerate()
            .map(|(i, (path, _))| format!("def p{i}: Path := {path}"))
            .collect::<Vec<_>>()
            .join("\n"),
        script(seed, length),
        start.join(", ")
    )
}

/// A folder holding [`START`].
fn start_folder(name: &str) -> PathBuf {
    let dir = work_dir(name);
    for (path, contents) in START {
        let file = dir.join(path);
        std::fs::create_dir_all(file.parent().expect("in a folder")).expect("make the folder");
        std::fs::write(file, contents).expect("write the file");
    }
    dir
}

/// Random scripts of operations give the same replies on the real disk, on
/// each runner, as on `Files.simulate`'s: the test that ties the proofs
/// about the model to the host (§3).
#[test]
fn files_scripts_agree_with_the_model_on_each_runner() {
    let sources = work_dir("conformance-sources");
    let mut runners: Vec<&[&str]> = vec![&[], &["--machine"], &["--reference"], &["--js"]];
    if cfg!(feature = "native") {
        runners.push(&["--native"]);
    }
    for seed in 1..=4 {
        let source = sources.join(format!("script{seed}.sw"));
        std::fs::write(&source, conformance_program(seed, 24)).expect("write the program");
        let model = run(&work_dir("conformance-model"), &[], &source, &["model"]);
        assert!(
            model.status.success(),
            "the model's run failed: {}",
            text(&model.stderr)
        );
        let replies = text(&model.stdout);
        assert_eq!(replies.lines().count(), 24, "{replies}");
        assert!(
            replies.contains(": ok ") && replies.contains(": error "),
            "a script with successes and failures: {replies}"
        );
        for flags in &runners {
            let dir = start_folder(&format!("conformance-{seed}"));
            let real = run(&dir, flags, &source, &[]);
            assert!(
                real.status.success(),
                "{flags:?} failed: {}",
                text(&real.stderr)
            );
            // A path with `..` is followed by the host and refused by the
            // model: those replies aren't compared.
            let compared = |out: &str| -> Vec<String> { out.lines().map(str::to_string).collect() };
            let (real, model) = (compared(&text(&real.stdout)), compared(&replies));
            assert_eq!(real.len(), model.len(), "seed {seed}, {flags:?}");
            for (real, model) in real.iter().zip(&model) {
                if !model.contains(NO_CLIMBING) {
                    assert_eq!(
                        real, model,
                        "seed {seed}, {flags:?}: the real disk and the model differ"
                    );
                }
            }
        }
    }
}

/// Each kind of error on the real disk, from a program, with the message
/// `FileError.show` gives; and `IO.printError` writes to standard error.
#[test]
fn files_errors_are_values_and_print_error_writes_to_standard_error() {
    let dir = work_dir("errors");
    std::fs::write(dir.join("bytes.bin"), [0x66, 0xff]).expect("write");
    std::fs::create_dir(dir.join("folder")).expect("make the folder");
    std::fs::write(dir.join("plain.txt"), "plain").expect("write");
    let source = work_dir("errors-source").join("errors.sw");
    std::fs::write(
        &source,
        r#"import Std (FileError, Files, IO, Path, Result, Text)

def say (result: Result a FileError): {IO} () := match result with
  | Ok x => IO.print "ok"
  | Err error => IO.printError "${error}"

def main(): {IO} () := Files.onDisk (() =>
  say (Files.read "missing.txt".toPath)
  say (Files.read "folder".toPath)
  say (Files.list "plain.txt".toPath)
  say (Files.read "plain.txt/inside".toPath)
  say (Files.read "bytes.bin".toPath)
  say (Files.write ("plain.txt".toPath, "replaced")))
"#,
    )
    .expect("write the program");
    for flags in [&[][..], &["--js"]] {
        std::fs::write(dir.join("plain.txt"), "plain").expect("write");
        let ran = run(&dir, flags, &source, &[]);
        assert!(ran.status.success(), "{flags:?}: {}", text(&ran.stderr));
        assert_eq!(text(&ran.stdout), "ok\n", "{flags:?}");
        assert_eq!(
            text(&ran.stderr),
            "missing.txt: no such file or folder\n\
             folder: is a folder, not a file\n\
             plain.txt: is a file, not a folder\n\
             plain.txt/inside: is a file, not a folder\n\
             bytes.bin: isn't UTF-8 text\n",
            "{flags:?}"
        );
        assert_eq!(
            std::fs::read_to_string(dir.join("plain.txt")).expect("read"),
            "replaced",
            "{flags:?}"
        );
    }
}

/// Every kind of error a file operation gives reads the same on each
/// runner, from inside `Files.onDisk`, in a program that also prints: the
/// words are those the runners gave when they performed `Files` themselves
/// (recorded from that build), the host's own for the last.
#[cfg(unix)]
#[test]
fn file_errors_read_the_same_on_each_runner() {
    use std::os::unix::fs::PermissionsExt;
    let source = work_dir("kinds-source").join("kinds.sw");
    std::fs::write(
        &source,
        r#"import Std (Entry, FileError, FileInfo, Files, IO, List, Nat, Path, Result, Text)

def say (label: Text) (result: Result a FileError): {IO} () := match result with
  | Ok x => IO.print "${label}: ok"
  | Err error => IO.print "${label}: ${error}"

def nul: Path := { parts = ["a\u{0}b"], absolute = False }

def main(): {IO} () := Files.onDisk (() =>
  say "read missing" (Files.read "missing.txt".toPath)
  say "read folder" (Files.read "folder".toPath)
  say "read under file" (Files.read "plain.txt/inside".toPath)
  say "read not text" (Files.read "bytes.bin".toPath)
  say "read locked" (Files.read "locked.txt".toPath)
  say "read nul" (Files.read nul)
  say "read by hand" (Files.read { parts = ["folder/", "", ".", "in.txt"], absolute = False })
  say "read start" (Files.read "".toPath)
  say "write folder" (Files.write ("folder".toPath, "x"))
  say "write no folder" (Files.write ("nowhere/x.txt".toPath, "x"))
  say "write read-only" (Files.write ("readonly.txt".toPath, "x"))
  say "write in locked folder" (Files.write ("lockedfolder/x.txt".toPath, "x"))
  say "write nul" (Files.write (nul, "x"))
  say "list file" (Files.list "plain.txt".toPath)
  say "list missing" (Files.list "nope".toPath)
  say "list locked" (Files.list "nolist".toPath)
  say "info missing" (Files.info "nope".toPath)
  say "info dangling" (Files.info "dangling".toPath)
  say "info nul" (Files.info nul)
  IO.print "${(Files.info "plain.txt".toPath).map (.size) |> .getOrElse 0}"
  IO.print "${(Files.list "folder".toPath).map (found => found.map (.name)) |> .getOrElse []}")
"#,
    )
    .expect("write the program");
    let mut runners: Vec<&[&str]> = vec![&[], &["--machine"], &["--reference"], &["--js"]];
    if cfg!(feature = "native") {
        runners.push(&["--native"]);
    }
    for flags in runners {
        let dir = work_dir("kinds");
        let mode = |name: &str, mode: u32| {
            std::fs::set_permissions(dir.join(name), std::fs::Permissions::from_mode(mode))
                .expect("set the permissions");
        };
        std::fs::write(dir.join("plain.txt"), "plain\n").expect("write");
        std::fs::write(dir.join("bytes.bin"), [0x66, 0xff]).expect("write");
        std::fs::write(dir.join("locked.txt"), "secret").expect("write");
        std::fs::write(dir.join("readonly.txt"), "ro").expect("write");
        for folder in ["folder", "lockedfolder", "nolist"] {
            std::fs::create_dir(dir.join(folder)).expect("make the folder");
        }
        std::fs::write(dir.join("folder/in.txt"), "in").expect("write");
        std::os::unix::fs::symlink("gone", dir.join("dangling")).expect("link");
        mode("locked.txt", 0o000);
        mode("readonly.txt", 0o444);
        mode("lockedfolder", 0o555);
        mode("nolist", 0o000);
        let ran = run(&dir, flags, &source, &[]);
        // So the folder can be removed by the next run of the test.
        mode("lockedfolder", 0o755);
        mode("nolist", 0o755);
        assert!(ran.status.success(), "{flags:?}: {}", text(&ran.stderr));
        assert_eq!(
            text(&ran.stdout),
            "read missing: missing.txt: no such file or folder\n\
             read folder: folder: is a folder, not a file\n\
             read under file: plain.txt/inside: is a file, not a folder\n\
             read not text: bytes.bin: isn't UTF-8 text\n\
             read locked: locked.txt: not permitted\n\
             read nul: a\0b: file name contained an unexpected NUL byte\n\
             read by hand: ok\n\
             read start: .: is a folder, not a file\n\
             write folder: folder: is a folder, not a file\n\
             write no folder: nowhere/x.txt: no such file or folder\n\
             write read-only: readonly.txt: not permitted\n\
             write in locked folder: lockedfolder/x.txt: not permitted\n\
             write nul: a\0b: file name contained an unexpected NUL byte\n\
             list file: plain.txt: is a file, not a folder\n\
             list missing: nope: no such file or folder\n\
             list locked: nolist: not permitted\n\
             info missing: nope: no such file or folder\n\
             info dangling: dangling: no such file or folder\n\
             info nul: a\0b: file name contained an unexpected NUL byte\n\
             6\n\
             [\"in.txt\"]\n",
            "{flags:?}"
        );
    }
}

/// The longest [`output_in_time`] gives a run, which takes a few seconds:
/// long enough for a loaded machine.
#[cfg(unix)]
const LONGEST_RUN: std::time::Duration = std::time::Duration::from_secs(120);

/// `command`'s output in `dir`, or a failed test if it takes over
/// [`LONGEST_RUN`]: it is then ended, so that a run which waits for ever
/// doesn't outlive the test.
#[cfg(unix)]
fn output_in_time(mut command: Command, dir: &Path) -> Output {
    let mut child = command
        .current_dir(dir)
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("start stitchwort");
    let started = std::time::Instant::now();
    // What it says is far too short to fill a pipe before it ends.
    while child.try_wait().expect("ask about the run").is_none() {
        if started.elapsed() > LONGEST_RUN {
            let _ = child.kill();
            let _ = child.wait();
            panic!("still running after {LONGEST_RUN:?}: {command:?}");
        }
        std::thread::sleep(std::time::Duration::from_millis(20));
    }
    child.wait_with_output().expect("the run's output")
}

/// A pipe nobody writes to is refused at once on every runner, by its own
/// name and through a link, and so is a device; what is listed and told of
/// a pipe is as for anything that is neither a file nor a folder. A file
/// through a link is read, and one of `/proc`, which says it is empty.
#[cfg(unix)]
#[test]
fn reading_a_pipe_nobody_writes_to_is_an_error_and_not_a_wait() {
    let source = work_dir("pipe-source").join("pipe.sw");
    std::fs::write(
        &source,
        r#"import Std (FileError, FileKind, Files, IO, List, Path, Result, Text)

def say (path: Text): {Files, IO} () := match Files.read path.toPath with
  | Ok text => IO.print (if text.length == 0 then "${path}: empty" else "${path}: read")
  | Err error => IO.print "${error}"

def isOther: FileKind → Bool := matches | FileKind.Other

def main(): {IO} () := Files.onDisk (() =>
  say "pipe"
  say "to-pipe"
  say "/dev/null"
  say "to-file"
  say "empty.txt"
  say "/proc/self/status"
  IO.print "${(Files.info "pipe".toPath).map (info => isOther info.kind)}"
  IO.print "${(Files.list ".".toPath).map (found => found.map (.name))}")
"#,
    )
    .expect("write the program");
    let dir = work_dir("pipe");
    let made = Command::new("mkfifo").arg(dir.join("pipe")).status();
    assert!(made.expect("run mkfifo").success());
    std::os::unix::fs::symlink("pipe", dir.join("to-pipe")).expect("link");
    std::fs::write(dir.join("file.txt"), "ordinary").expect("write");
    std::fs::write(dir.join("empty.txt"), "").expect("write");
    std::os::unix::fs::symlink("file.txt", dir.join("to-file")).expect("link");
    let proc = if cfg!(target_os = "linux") {
        "/proc/self/status: read"
    } else {
        "/proc/self/status: no such file or folder"
    };
    let mut runners: Vec<&[&str]> = vec![&["--machine"], &["--reference"], &["--js"]];
    if cfg!(feature = "native") {
        runners.push(&["--native"]);
    }
    for flags in runners {
        let mut command = common::cli_with("run", flags);
        command.args(["--cache-dir", CACHE]).arg(&source);
        let ran = output_in_time(command, &dir);
        assert!(ran.status.success(), "{flags:?}: {}", text(&ran.stderr));
        assert_eq!(
            text(&ran.stdout),
            format!(
                "pipe: not a regular file, so it isn't read\n\
                 to-pipe: not a regular file, so it isn't read\n\
                 /dev/null: not a regular file, so it isn't read\n\
                 to-file: read\n\
                 empty.txt: empty\n\
                 {proc}\n\
                 Ok True\n\
                 Ok [\"empty.txt\", \"file.txt\", \"pipe\", \"to-file\", \"to-pipe\"]\n"
            ),
            "{flags:?}"
        );
    }
}

/// `main` can't have `Files` in its own row: the error says what to write.
#[test]
fn a_main_with_files_in_its_row_is_told_to_wrap_its_body() {
    let dir = work_dir("row");
    let source = dir.join("row.sw");
    std::fs::write(
        &source,
        "import Std (Files, IO, Path, Result)\n\n\
         def main(): {Files, IO} () := IO.print \"${(Files.read \"a\".toPath).isOk}\"\n",
    )
    .expect("write the program");
    for flags in [&[][..], &["--reference"], &["--js"]] {
        let ran = run(&dir, flags, &source, &[]);
        let errors = text(&ran.stderr);
        assert_eq!(ran.status.code(), Some(1), "{flags:?}: {errors}");
        assert!(
            errors.contains("[E-MAIN-TYPE]")
                && errors.contains("wrap its body in `Files.onDisk`")
                && !errors.contains("for example"),
            "{flags:?}: {errors}"
        );
    }
}

/// The note about `Files.onDisk` is for the library's `Files` only, and a
/// `Files.read` in a `main` without the wrapper is told of it too.
#[test]
fn the_advice_to_wrap_main_is_for_the_library_s_files() {
    let dir = work_dir("advice");
    let own = dir.join("own.sw");
    std::fs::write(
        &own,
        "ability Files where\n  ping: () → {Files} ()\n\n\
         def main(): {Files, IO} () := Files.ping ()\n",
    )
    .expect("write the program");
    let errors = text(&run(&dir, &[], &own, &[]).stderr);
    assert!(
        errors.contains("[E-MAIN-TYPE]") && !errors.contains("Files.onDisk"),
        "{errors}"
    );
    let bare = dir.join("bare.sw");
    std::fs::write(
        &bare,
        "import Std (Files, IO, Path, Result)\n\n\
         def main(): {IO} () := IO.print \"${(Files.read \"a\".toPath).isOk}\"\n",
    )
    .expect("write the program");
    let errors = text(&run(&dir, &[], &bare, &[]).stderr);
    assert!(
        errors.contains("[E-ABILITY]") && errors.contains("wrap the body in `Files.onDisk`"),
        "{errors}"
    );
}

/// `--js` refuses a program that calls a host operation Node has no code
/// for by `IO.host` itself, before it prints; a program that only holds
/// such a name as a text runs. The sockets' operations are the ones Node
/// lacks, and only a Unix host has them at all; the disk's it performs.
#[cfg(unix)]
#[test]
fn js_refuses_by_the_operations_a_program_calls() {
    let dir = work_dir("js-names");
    let direct = dir.join("direct.sw");
    std::fs::write(
        &direct,
        "import Std (Host, IO)\n\n\
         def main(): {IO} () :=\n  IO.print \"start\"\n  \
         IO.print \"${(IO.host (\"net.close\", Host.Wire.Number 0)).asText}\"\n",
    )
    .expect("write the program");
    let ran = run(&dir, &["--js"], &direct, &[]);
    assert_eq!(text(&ran.stdout), "");
    let errors = text(&ran.stderr);
    assert!(
        errors.contains("[E-JS-HOST]") && errors.contains("the host operation `net.close`"),
        "{errors}"
    );
    let mention = dir.join("mention.sw");
    std::fs::write(
        &mention,
        "def main(): {IO} () := IO.print \"file.read and net.send are names\"\n",
    )
    .expect("write the program");
    let ran = run(&dir, &["--js"], &mention, &[]);
    assert_eq!(text(&ran.stdout), "file.read and net.send are names\n");
    let disk = dir.join("disk.sw");
    std::fs::write(
        &disk,
        "import Std (Host, IO)\n\n\
         def main(): {IO} () :=\n  \
         IO.print \"${(IO.host (\"file.read\", Host.Wire.Number 1)).asText}\"\n",
    )
    .expect("write the program");
    let ran = run(&dir, &["--js"], &disk, &[]);
    assert_eq!(text(&ran.stdout), "None\n", "{}", text(&ran.stderr));
}

/// The program the invariant test checks: `main` overwrites its own source
/// and writes a marker file, and a test runs the same code, handled by
/// `Files.simulate`.
const VANDAL: &str = r#"import Std (Disk, Files, IO, Pair, Path, Result, Text)

def vandalise(): {Files} () :=
  Files.write ("vandal.sw".toPath, "gone")
  Files.write ("marker.txt".toPath, "here")
  ()

def main(): {IO} () := Files.onDisk vandalise

test "vandalise writes the marker on a pretend disk" :=
  (Files.simulate Disk.empty vandalise).fst.read "marker.txt".toPath == Ok "here"
"#;

/// Checking and testing a program never perform its file operations
/// (§2.4): after `check` and `test` of a `main` that overwrites its own
/// source, the source is as it was and there's no marker. Running it does
/// both, which shows the program would have.
#[test]
fn checking_and_testing_never_touch_files() {
    let dir = work_dir("invariant");
    let source = dir.join("vandal.sw");
    std::fs::write(&source, VANDAL).expect("write the program");
    for subcommand in ["check", "test"] {
        let mut command = common::cli_plain(subcommand);
        command.args(["--cache-dir", CACHE]).arg("vandal.sw");
        let done = output(command, &dir);
        assert!(
            done.status.success(),
            "{subcommand}: {}{}",
            text(&done.stdout),
            text(&done.stderr)
        );
        assert_eq!(
            std::fs::read_to_string(&source).expect("read"),
            VANDAL,
            "{subcommand} changed the source"
        );
        assert!(
            !dir.join("marker.txt").exists(),
            "{subcommand} wrote the marker"
        );
    }
    let ran = run(&dir, &[], &source, &[]);
    assert!(ran.status.success(), "{}", text(&ran.stderr));
    assert_eq!(std::fs::read_to_string(&source).expect("read"), "gone");
    assert!(dir.join("marker.txt").exists());
}

/// `--js` performs the disk's host operations with Node's own: the program
/// that overwrites its source and writes a marker does both.
#[test]
fn files_under_js_are_read_and_written() {
    let dir = work_dir("js");
    let source = dir.join("vandal.sw");
    std::fs::write(&source, VANDAL).expect("write the program");
    let ran = run(&dir, &["--js"], &source, &[]);
    assert!(ran.status.success(), "{}", text(&ran.stderr));
    assert_eq!(std::fs::read_to_string(&source).expect("read"), "gone");
    assert_eq!(
        std::fs::read_to_string(dir.join("marker.txt")).expect("read"),
        "here"
    );
    // No temporary file is left beside them.
    let mut names: Vec<String> = std::fs::read_dir(&dir)
        .expect("list")
        .map(|entry| {
            entry
                .expect("an entry")
                .file_name()
                .into_string()
                .expect("a name")
        })
        .collect();
    names.sort();
    assert_eq!(names, ["marker.txt", "vandal.sw"]);
}

/// What the scripts and the error cases above don't reach, the same under
/// Node as on the machine: a listing's order (by scalar value, where a
/// JavaScript sort goes by UTF-16 unit) and its kinds, a name that isn't
/// UTF-8, a leading byte-order mark kept, a write through a link and one
/// that keeps the file's permissions, and a file's size in bytes.
#[cfg(unix)]
#[test]
fn listings_links_and_permissions_agree_under_js() {
    use std::os::unix::ffi::OsStrExt;
    use std::os::unix::fs::PermissionsExt;
    let source = work_dir("corners-source").join("corners.sw");
    std::fs::write(
        &source,
        r#"import Std (Char, Entry, FileError, FileInfo, FileKind, Files, IO, List, Nat, Path, Result, Text)
import Std.FileKind (File, Folder, Other)

def kindName: (kind: FileKind) → Text
  | File => "file"
  | Folder => "folder"
  | Other => "other"

def points (text: Text): List Nat := text.toList.map (.toNat)

def main(): {IO} () := Files.onDisk (() =>
  match Files.list "names".toPath with
    | Ok found => found.forEach (e => IO.print "${points e.name} ${kindName e.kind}")
    | Err error => IO.print "${error}"
  IO.print "${(Files.read "bom.txt".toPath).map points}"
  IO.print "${(Files.write ("link".toPath, "through")).isOk}"
  IO.print "${(Files.write ("fresh".toPath, "made")).isOk}"
  IO.print "${(Files.write ("private.txt".toPath, "é")).isOk}"
  IO.print "${(Files.info "private.txt".toPath).map (.size)}"
  IO.print "${(Files.info "names".toPath).map (.size)}"
  IO.print "${(Files.info "/".toPath).map (i => kindName i.kind)}"
  IO.print "${(Files.write ("/".toPath, "x")).isOk}"
  IO.print "${(Files.write ("names/..".toPath, "x")).isOk}")
"#,
    )
    .expect("write the program");
    let mut outputs = Vec::new();
    for flags in [&[][..], &["--js"]] {
        let dir = work_dir("corners");
        let names = dir.join("names");
        std::fs::create_dir(&names).expect("make the folder");
        for name in ["b", "Z", "\u{ff5e}", "\u{1f600}", "é"] {
            std::fs::write(names.join(name), "").expect("write");
        }
        // macOS refuses to make a file whose name isn't UTF-8.
        if cfg!(target_os = "linux") {
            std::fs::write(
                names.join(std::ffi::OsStr::from_bytes(b"bad\xff\xfename")),
                "",
            )
            .expect("write");
        }
        std::fs::create_dir(names.join("sub")).expect("make the folder");
        std::os::unix::fs::symlink("sub", names.join("to-sub")).expect("link");
        std::os::unix::fs::symlink("gone", names.join("to-nothing")).expect("link");
        std::fs::write(dir.join("bom.txt"), "\u{feff}a").expect("write");
        std::fs::write(dir.join("target.txt"), "old").expect("write");
        std::os::unix::fs::symlink("target.txt", dir.join("link")).expect("link");
        std::fs::write(dir.join("private.txt"), "old").expect("write");
        std::fs::set_permissions(
            dir.join("private.txt"),
            std::fs::Permissions::from_mode(0o640),
        )
        .expect("set the permissions");
        let ran = run(&dir, flags, &source, &[]);
        assert!(ran.status.success(), "{flags:?}: {}", text(&ran.stderr));
        assert!(
            std::fs::symlink_metadata(dir.join("link"))
                .expect("the link")
                .file_type()
                .is_symlink(),
            "{flags:?}"
        );
        assert_eq!(
            std::fs::read_to_string(dir.join("target.txt")).expect("read"),
            "through",
            "{flags:?}"
        );
        let mode = |name: &str| {
            std::fs::metadata(dir.join(name))
                .expect("the file")
                .permissions()
                .mode()
                & 0o777
        };
        assert_eq!(mode("private.txt"), 0o640, "{flags:?}");
        // A new file's permissions are the system's for one, not the
        // temporary file's.
        std::fs::write(dir.join("plain"), "").expect("write");
        assert_eq!(mode("fresh"), mode("plain"), "{flags:?}");
        let left: Vec<_> = std::fs::read_dir(&dir)
            .expect("list")
            .map(|entry| entry.expect("an entry").file_name())
            .filter(|name| name.to_string_lossy().ends_with(".tmp"))
            .collect();
        assert!(left.is_empty(), "{flags:?}: {left:?}");
        outputs.push(text(&ran.stdout));
    }
    assert_eq!(outputs[1], outputs[0], "`--js` and the machine differ");
    let not_utf8 = "[98, 97, 100, 65533, 65533, 110, 97, 109, 101] file\n";
    let listed = if cfg!(target_os = "linux") {
        outputs[0].replacen(not_utf8, "", 1)
    } else {
        outputs[0].clone()
    };
    assert_eq!(outputs[0].contains(not_utf8), cfg!(target_os = "linux"));
    assert_eq!(
        listed,
        "[90] file\n\
         [98] file\n\
         [115, 117, 98] folder\n\
         [116, 111, 45, 110, 111, 116, 104, 105, 110, 103] other\n\
         [116, 111, 45, 115, 117, 98] folder\n\
         [233] file\n\
         [65374] file\n\
         [128512] file\n\
         Ok [65279, 97]\n\
         True\nTrue\nTrue\n\
         Ok 2\nOk 0\nOk \"folder\"\n\
         False\nFalse\n"
    );
}

/// A `main` with every ability that reaches the runner: `Files` through
/// `Files.onDisk` and `IO`, then `Fail` from inside a `Partial` loop, which
/// passes out through the handler. Each operation must reach its own
/// ability through the row's layout (`MainRow::layout`).
pub const EVERY_ABILITY: &str = r#"import Std (Fail, FileError, Files, IO, Nat, Path, Result, Text)
import Std.Fail (fail)

def countdown (n: Nat): {Files, IO, Fail, Partial} () :=
  if n == 0 then fail "lift-off failed"
  else
    Files.write ("count.txt".toPath, "${n}")
    countdown (n - 1)

def main(): {IO, Fail, Partial} () := Files.onDisk (() =>
  Files.write ("start.txt".toPath, "go")
  IO.print (Files.read "start.txt".toPath |> .getOrElse "?")
  IO.printError "counting"
  countdown 3)
"#;

#[test]
fn a_main_with_files_io_fail_and_partial_runs_on_each_runner() {
    let source = work_dir("every-source").join("every.sw");
    std::fs::write(&source, EVERY_ABILITY).expect("write the program");
    let mut runners: Vec<&[&str]> = vec![&[], &["--machine"], &["--reference"], &["--js"]];
    if cfg!(feature = "native") {
        runners.push(&["--native"]);
    }
    for flags in runners {
        let dir = work_dir("every");
        let ran = run(&dir, flags, &source, &[]);
        assert_eq!(
            ran.status.code(),
            Some(1),
            "{flags:?}: {}",
            text(&ran.stderr)
        );
        assert_eq!(text(&ran.stdout), "go\n", "{flags:?}");
        assert_eq!(
            text(&ran.stderr),
            "counting\nerror: lift-off failed\n",
            "{flags:?}"
        );
        assert_eq!(
            std::fs::read_to_string(dir.join("count.txt")).expect("written"),
            "1",
            "{flags:?}"
        );
    }
}

/// Writes two long texts to `out.txt` in turn, without end, saying
/// `writing` on the error stream before the first.
#[cfg(unix)]
const REWRITING: &str = r#"import Std (Files, IO, Nat, Text)

def again: (left: Nat) → (first second: Text) → {Files, IO} ()
  | Zero, _, _ => IO.print "finished"
  | Succ less, first, second =>
    match Files.write ("out.txt".toPath, first) with
      | Ok _ => again less second first
      | Err error => IO.print "${error}"

def main(): {IO} () := Files.onDisk (() =>
  let long := Text.repeat "x" 8000000
  IO.printError "writing"
  again 1000000 long (long ++ "y"))
"#;

/// A program ended by a signal while it writes a file leaves the file whole
/// (one text or the other) and no temporary file beside it. The signal
/// comes while the program does nothing but write, so nearly always in the
/// middle of a write.
#[cfg(unix)]
#[test]
fn a_signal_in_the_middle_of_a_write_leaves_no_temporary_file() {
    use std::io::{BufRead, BufReader};

    use nix::sys::signal::{Signal, kill};
    use nix::unistd::Pid;

    let source = work_dir("rewriting-source").join("rewriting.sw");
    std::fs::write(&source, REWRITING).expect("write the program");
    for flags in [&[][..], &["--machine"]] {
        let dir = work_dir("rewriting");
        let mut command = common::cli_with("run", flags);
        command
            .args(["--cache-dir", CACHE])
            .arg(&source)
            .current_dir(&dir)
            .stdin(Stdio::null())
            .stdout(Stdio::null())
            .stderr(Stdio::piped());
        let mut child = command.spawn().expect("start stitchwort");
        let mut said = BufReader::new(child.stderr.take().expect("its error stream"));
        let mut line = String::new();
        said.read_line(&mut line).expect("read its first line");
        assert_eq!(line, "writing\n", "{flags:?}");
        std::thread::sleep(std::time::Duration::from_millis(400));
        kill(Pid::from_raw(child.id() as i32), Signal::SIGTERM).expect("signal the program");
        let status = child.wait().expect("wait for the program");
        assert_eq!(
            std::os::unix::process::ExitStatusExt::signal(&status),
            Some(Signal::SIGTERM as i32),
            "{flags:?}"
        );
        let mut names: Vec<String> = std::fs::read_dir(&dir)
            .expect("list the folder")
            .map(|entry| {
                entry
                    .expect("an entry")
                    .file_name()
                    .to_string_lossy()
                    .into_owned()
            })
            .collect();
        names.sort();
        assert_eq!(names, ["out.txt"], "{flags:?}");
        let length = std::fs::metadata(dir.join("out.txt"))
            .expect("the file")
            .len();
        assert!(
            length == 8_000_000 || length == 8_000_001,
            "{flags:?}: {length} bytes"
        );
    }
}
