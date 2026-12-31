//! `stitchwort run --js` against `stitchwort run`: the same program, run
//! both ways with the same standard input, must print the same and end the
//! same way. Requires `node` on the PATH (the Nix dev shell, and the
//! flake's checks, provide it).

use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};

use crate::common;
use crate::temp_source::TempSource;

use stitchwort_cli::driver::par_map;

/// The check cache every test here shares: the library replays from it
/// instead of being checked from source by each of the many `stitchwort`
/// processes (about 10 s of CPU each). Keys hold the sources by content, so
/// sharing is safe; the first writers fill it concurrently, which the cache
/// allows (as in `build.rs`).
const CACHE: &str = concat!(env!("CARGO_TARGET_TMPDIR"), "/run-js-tests-cache");

/// Stack for the pool threads that wait on child processes.
const STACK: usize = 8 * 1024 * 1024;

/// Writes `source` to a temporary file called `name`.
fn source_file(name: &str, source: &str) -> TempSource {
    TempSource::new("stitchwort-run-js-test", name, source)
}

fn examples() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples/accept")
}

/// Whether `name` matches `filter`: unset or empty means every one, otherwise
/// only those whose name contains one of its comma-separated substrings.
fn matches(filter: &str, name: &str) -> bool {
    filter.is_empty()
        || filter
            .split(',')
            .map(str::trim)
            .any(|part| !part.is_empty() && name.contains(part))
}

/// Whether the example called `name` should run: `EXAMPLES` unset or empty
/// means every example, otherwise only those whose name contains one of its
/// comma-separated substrings.
fn wanted(name: &str) -> bool {
    std::env::var("EXAMPLES").map_or(true, |filter| matches(&filter, name))
}

#[test]
fn examples_filter_takes_a_comma_separated_list() {
    assert!(matches("parse", "parse-basics.sw"));
    assert!(!matches("parse", "safe-fields.sw"));
    assert!(matches("parse,safe-fields", "safe-fields.sw"));
    assert!(matches("safe-fields, parse", "parse-basics.sw"));
    assert!(!matches("other,none", "parse-basics.sw"));
    assert!(
        matches("", "anything.sw"),
        "an empty filter keeps everything"
    );
}

/// A part that matches nothing fails, and a part that matches still counts
/// beside one that needs no match.
#[test]
fn a_filter_part_that_matches_nothing_is_an_error() {
    let names = vec!["parse-basics.sw".to_string(), "safe-fields.sw".to_string()];
    assert!(common::filter_error("parse,safe-fields", &names, "example file name").is_none());
    assert!(common::filter_error("", &names, "example file name").is_none());
    let message = common::filter_error("examples", &names, "example file name").unwrap();
    assert!(
        message.contains("EXAMPLES=examples matches no example (did you mean"),
        "{message}"
    );
    assert!(
        message.contains("EXAMPLES filters by example file name"),
        "{message}"
    );
    let message = common::filter_error("parse,examples", &names, "example file name").unwrap();
    assert!(
        message.contains("part that matches no example: `examples`"),
        "{message}"
    );
}

/// Whether `EXAMPLES` is filtering the examples.
fn filtering() -> bool {
    std::env::var("EXAMPLES").is_ok_and(|filter| !filter.is_empty())
}

/// Runs `stitchwort run [--js] path` with `input` piped to it.
fn run(path: &Path, js: bool, input: &[u8]) -> Output {
    let mut command = if js {
        let mut command = crate::common::cli_plain("run");
        command.arg("--js");
        command
    } else {
        crate::common::cli("run")
    };
    command.args(["--cache-dir", CACHE]);
    let mut child = command
        .arg(path)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("start stitchwort");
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

fn text(bytes: &[u8]) -> String {
    String::from_utf8_lossy(bytes).into_owned()
}

/// Runs `path` both ways with `input`: both must print the same, exit the
/// same way, and, unless `same_errors` is false, report the same errors.
/// What `run --js` printed.
fn same_both_ways(path: &Path, input: &[u8], same_errors: bool) -> Output {
    let rust = run(path, false, input);
    let js = run(path, true, input);
    let context = || {
        format!(
            "{} with input {:?}\n--- run stderr ---\n{}\n--- run --js stderr ---\n{}",
            path.display(),
            text(input),
            text(&rust.stderr),
            text(&js.stderr)
        )
    };
    assert_eq!(text(&rust.stdout), text(&js.stdout), "{}", context());
    assert_eq!(rust.status.code(), js.status.code(), "{}", context());
    if same_errors {
        assert_eq!(text(&rust.stderr), text(&js.stderr), "{}", context());
    }
    js
}

/// Every example with a `main`, with input that the interactive ones read.
#[test]
fn examples_print_the_same_both_ways() {
    // This binary runs only `accept`, but a part naming any example or
    // project is a real selection (only one that names nothing is a mistake).
    let _unknown = common::check_examples_env(
        &common::all_names(),
        "example file name (or project folder name)",
    );
    let mut entries: Vec<_> = std::fs::read_dir(examples())
        .expect("read examples")
        .map(|e| e.expect("read entry").path())
        .filter(|p| p.extension().is_some_and(|e| e == "sw"))
        .filter(|p| wanted(&p.file_name().unwrap().to_string_lossy()))
        .collect();
    entries.sort();
    // Each example (three inputs, two runs each) is a few child processes:
    // they run on the thread pool, and the names of those that ran come back
    // in order.
    let ran: Vec<String> = par_map(STACK, &entries, |path| {
        let source = std::fs::read_to_string(path).expect("read example");
        if !(source.contains("def main()") || source.contains("def main ()")) {
            return None;
        }
        // The first two end in an unhandled `Fail` on purpose; see below. The
        // last uses the network, which Node has no code for.
        if ["(run: fails)", "(run: random)", "(run: network)"]
            .iter()
            .any(|mark| source.contains(mark))
        {
            return None;
        }
        // A `main` returning an `ExitStatus` ends with a status of its own
        // (`a_main_returning_an_exit_status_exits_with_it` checks which).
        let returns_status = source
            .lines()
            .any(|l| l.starts_with("def main") && l.contains("ExitStatus"));
        for input in [&b""[..], b"Ada\n3\n4\n\n", b"one\ntwo\r\nthree"] {
            let js = same_both_ways(path, input, true);
            assert!(
                returns_status || js.status.success(),
                "{} with input {:?} exited with {:?}: {}",
                path.display(),
                text(input),
                js.status.code(),
                text(&js.stderr)
            );
        }
        Some(path.file_name().unwrap().to_string_lossy().into_owned())
    })
    .into_iter()
    .flatten()
    .collect();
    // The examples this covers, so that losing one is noticed.
    if !filtering() {
        for name in [
            "adder.sw",
            "adder-fuel.sw",
            "cat.sw",
            "collatz.sw",
            "partial.sw",
            "partial-handlers.sw",
        ] {
            assert!(ran.iter().any(|r| r == name), "{name} wasn't run: {ran:?}");
        }
    }
}

/// `readLine` and `readAll` at the edges of the input: line endings, the
/// last line without one, the end, and invalid UTF-8 (E-IO, with the same
/// line number).
#[test]
fn reading_matches_the_rust_runner() {
    let path = source_file(
        "reading.sw",
        r#"
import Std (Nat, Text)

def show : Option Text -> Text
  | None => "<none>"
  | Some t  => "[" ++ t ++ "]"

def main () : {IO} () :=
  IO.print (show (IO.readLine ()))
  IO.print (show (IO.readLine ()))
  let rest := IO.readAll ()
  IO.print ("rest " ++ Nat.toText (Text.length rest) ++ ": [" ++ rest ++ "]")
  IO.print (show (IO.readLine ()))
  IO.print ("again [" ++ IO.readAll () ++ "]")
"#,
    );
    let inputs: &[&[u8]] = &[
        b"",
        b"\n",
        b"a",
        b"a\n",
        b"a\r\nb\r\n",
        b"a\rb",
        b"a\nb\r",
        b"\n\nx\ny",
        b"a\nb\nc\r\nd",
        "h\u{e9}llo\nw\u{f6}rld\n\u{1f600}\n".as_bytes(),
        "\u{feff}bom\n".as_bytes(),
        b"\xff\n",
        b"a\n\xc3\n",
        b"a\nb\nc\nd\xffe\n",
        b"a\nb\nc\nd\ne\xf0\x9f\x98",
    ];
    for input in inputs {
        same_both_ways(&path, input, true);
    }
}

/// Long input, read a line at a time by a partial loop.
#[test]
fn a_long_input_is_read_line_by_line() {
    let input: String = (0..20_000).map(|i| format!("line {i}\n")).collect();
    let js = same_both_ways(&examples().join("cat.sw"), input.as_bytes(), true);
    assert_eq!(text(&js.stdout), input);
}

/// Non-tail recursion over a 500,000-element list would overflow Node's
/// default stack: the program runs in a worker with a large one.
#[test]
fn deep_recursion_over_a_long_list_runs() {
    let path = source_file(
        "long.sw",
        r#"
import Std (List, Nat)

def total : List Nat -> Nat
  | Nil       => 0
  | Cons x xs => x + total xs

def main () : {IO} () :=
  let xs := List.map (List.range 0 500000) (i => (i * 7919) % 500000)
  IO.print (Nat.toText (total xs))
  IO.print (Nat.toText (total (List.take (List.sort xs) 3)))
"#,
    );
    let js = run(&path, true, b"");
    assert!(js.status.success(), "{}", text(&js.stderr));
    assert_eq!(text(&js.stdout), "124999750000\n3\n");
}

/// SW-3802: the generator writes a list literal in a loop, so its length
/// doesn't use the generator's stack (a 20,000-element literal used to hit
/// the depth guard in a debug build, and, in any build, a stack this small).
#[test]
fn a_long_list_literal_generates_in_a_small_stack() {
    const SMALL: usize = 2 * 1024 * 1024;
    let elements: Vec<String> = (0..20_000).map(|i| i.to_string()).collect();
    let source = format!(
        "import Std (List, Nat)\n\ndef xs: List Nat := [{}]\n\ndef main () : {{IO}} () := IO.print (Nat.toText xs.length)\n",
        elements.join(", ")
    );
    let generated = stitchwort_cli::driver::with_stack(SMALL, move || {
        let mut session = stitchwort_cli::driver::Session::for_stack(SMALL);
        session
            .load("long.sw", &source)
            .unwrap_or_else(|e| panic!("{e:?}"));
        let main = session.main().expect("a main");
        session
            .extract_program(&main)
            .map(|program| program.module.len())
            .map_err(|d| d.into_data().message)
    });
    assert!(
        matches!(generated, Ok(len) if len > 20_000),
        "{generated:?}"
    );
}

/// Running out of the engine's resources (here, a string too long for it)
/// is E-RESOURCE, pointing at `main`, after what was printed before. The
/// length comes from the input, so the checker can't compute it first.
/// (`stitchwort run` would take all the memory it could.)
#[test]
fn running_out_of_resources_is_reported() {
    let path = source_file(
        "grow.sw",
        r#"
import Std (Nat, Text)

def grow : Nat -> Text -> Text
  | 0,      t => t
  | Succ n, t => grow n (t ++ t)

def main () : {IO} () :=
  IO.print "before"
  let n := Text.length (IO.readAll ())
  IO.print (Nat.toText (Text.length (grow n "x")))
"#,
    );
    let js = run(&path, true, &[b'.'; 40]);
    assert_eq!(js.status.code(), Some(2), "{}", text(&js.stderr));
    assert_eq!(text(&js.stdout), "before\n");
    let stderr = text(&js.stderr);
    assert!(
        stderr.contains(
            "[E-RESOURCE] Error: ran out of resources: it needed a text of more characters than a \
             text can hold (in Node.js)"
        ),
        "{stderr}"
    );
    assert!(stderr.contains("while running this program"), "{stderr}");
}

/// A repeat too long for the engine says how long the text would be, as the
/// other ways to run a program do (SW-8997).
#[test]
fn a_repeat_too_long_for_node_says_how_long() {
    let path = source_file(
        "repeat-too-long.sw",
        r#"
import Std (IO, Nat, Text)

def main (): {IO} () :=
  let n := (IO.readAll ()).trim.toNat.getOr 0
  IO.print "${(Text.repeat "a😀" n).length}"
"#,
    );
    let js = run(&path, true, b"1000000000000");
    assert_eq!(js.status.code(), Some(2), "{}", text(&js.stderr));
    assert!(
        text(&js.stderr).starts_with(
            "[E-RESOURCE] Error: ran out of resources: it needed a text of 2,000,000,000,000 \
             characters, more than a text can hold (in Node.js)"
        ),
        "{}",
        text(&js.stderr)
    );
}

/// `Text.concat` of a thousand texts of five million characters says that
/// the text is too long, as native code does, rather than run out of memory
/// building it (SW-8990); of small ones, it's the same text both ways.
/// Node's heap is kept small so that this fails soon if it builds them.
#[test]
fn a_concat_too_long_for_node_is_refused_before_it_is_built() {
    let path = source_file(
        "concat.sw",
        r#"
import Std (IO, List, Nat, Text)

def main (): {IO} () :=
  IO.print (Text.concat ["é😀", "", "\u{E000}b", "😁"] ++ Text.concat [] ++ Text.concat ["c"])
  let n := (IO.readAll ()).trim.toNat.getOr 0
  let part := Text.repeat "ab😀de" n
  let parts := (List.range 0 1000).map (_ => part)
  IO.print "${(Text.concat parts).length}"
"#,
    );
    let small = same_both_ways(&path, b"20", false);
    assert_eq!(text(&small.stdout), "é😀\u{E000}b😁c\n100000\n");
    let million = source_file("concat.txt", "1000000");
    let output = crate::common::cli_plain("run")
        .args(["--js", "--cache-dir", CACHE])
        .arg(&path)
        .env("NODE_OPTIONS", "--max-old-space-size=300")
        .stdin(std::fs::File::open(&million).expect("open the input"))
        .output()
        .expect("run stitchwort");
    let stderr = text(&output.stderr);
    assert_eq!(output.status.code(), Some(2), "{stderr}");
    assert!(
        stderr.contains(
            "ran out of resources: it needed a text of more characters than a text can hold"
        ),
        "{stderr}"
    );
}

/// The same of `Text.joinWith` and `List.joinWith`, on every runner that has
/// natives: too long a text is refused before any of it is copied, also
/// where only the separators make it too long, and small joins are what the
/// definition says. (SW-9000: without a native each ran until the memory was
/// full, so run this under a memory cap.)
#[test]
fn a_join_too_long_for_a_text_is_refused_before_it_is_built() {
    let path = source_file(
        "join-with.sw",
        r#"
import Std (IO, List, Nat, Text)

def main (): {IO} () :=
  IO.print (Text.joinWith ["é😀", "", "\u{E000}b", "😁"] "→😀" ++ Text.joinWith [] "x" ++ Text.joinWith ["c"] "x")
  IO.print (["a", "", "b"].joinWith "")
  let n := (IO.readAll ()).trim.toNat.getOr 0
  let part := Text.repeat "ab😀de" (n / 10)
  let parts := (List.range 0 1000).map (_ => if n % 10 == 0 then part else "")
  IO.print "${(if n % 10 == 2 then parts.joinWith part else Text.joinWith parts (if n % 10 == 0 then "😀" else part)).length}"
"#,
    );
    let small = "é😀→😀→😀\u{E000}b→😀😁c\nab\n";
    for (input, length) in [("200", 100_999), ("201", 99_900), ("202", 99_900)] {
        let ran = same_both_ways(&path, input.as_bytes(), false);
        assert_eq!(text(&ran.stdout), format!("{small}{length}\n"));
    }
    for flag in ["--native", "--machine", "--js"] {
        if flag == "--native" && !cfg!(feature = "native") {
            continue;
        }
        for input in ["10000000", "10000001", "10000002"] {
            let file = source_file("join-with.txt", input);
            let output = crate::common::cli_plain("run")
                .args([flag, "--cache-dir", CACHE])
                .arg(&path)
                .env("NODE_OPTIONS", "--max-old-space-size=300")
                .stdin(std::fs::File::open(&file).expect("open the input"))
                .output()
                .expect("run stitchwort");
            let stderr = text(&output.stderr);
            assert_eq!(output.status.code(), Some(2), "{flag} {input}: {stderr}");
            assert_eq!(text(&output.stdout), small, "{flag} {input}");
            assert!(
                stderr.contains("more than a text can hold")
                    || stderr.contains("a text of more characters than a text can hold"),
                "{flag} {input}: {stderr}"
            );
        }
    }
}

/// Running out of stack names the function that recursed (from the engine's
/// stack trace).
#[test]
fn running_out_of_stack_names_the_function() {
    let path = source_file(
        "deep.sw",
        r#"
import Std (List, Nat)

def build (n: Nat): List Nat :=
  match n with
    | 0 => []
    | Succ m => List.append (build m) [n]

def main () : {IO} () := IO.print (Nat.toText (build 20000000).length)
"#,
    );
    let js = run(&path, true, b"");
    assert_eq!(js.status.code(), Some(2), "{}", text(&js.stderr));
    let stderr = text(&js.stderr);
    assert!(stderr.contains("[E-RESOURCE]"), "{stderr}");
    assert!(stderr.contains("`Main.build`"), "{stderr}");
}

/// Without Node, `run --js` says what's missing.
#[test]
fn a_missing_node_is_reported() {
    let path = examples().join("collatz.sw");
    let output = Command::new(env!("CARGO_BIN_EXE_stitchwort"))
        .args(["run", "--cache-dir", CACHE, "--js"])
        .arg(&path)
        .env("PATH", "")
        .output()
        .expect("run stitchwort");
    assert_eq!(output.status.code(), Some(1));
    assert!(
        text(&output.stderr).contains("needs Node.js"),
        "{}",
        text(&output.stderr)
    );
}

/// A program that doesn't check isn't run.
#[test]
fn type_errors_stop_it_before_node() {
    let path = source_file("bad.sw", "def main () : {IO} () := IO.print 3\n");
    let js = same_both_ways(&path, b"", true);
    assert_eq!(js.status.code(), Some(1));
}

/// `SafeNat` and `SafeInt` are ordinary records inside a program, so
/// `run --js` prints what `run` does: the `number` codec only applies at an
/// export's boundary (SW-337).
#[test]
fn safe_numbers_print_the_same_both_ways() {
    let path = source_file(
        "safe-numbers.sw",
        r#"
import Std (Int, Nat, Option, SafeInt, SafeNat, Text)

def show : Option SafeNat -> Text
  | None   => "too big"
  | Some n => Nat.toText n.value

def showInt : Option SafeInt -> Text
  | None   => "out of range"
  | Some n => Int.toText n.value

def main () : {IO} () :=
  IO.print (show (SafeNat.ofNat 5))
  IO.print (show (SafeNat.ofNat 9007199254740991))
  IO.print (show (SafeNat.ofNat 9007199254740992))
  IO.print (showInt (SafeInt.ofInt (-9007199254740991)))
  IO.print (showInt (SafeInt.ofInt (-9007199254740992)))
"#,
    );
    let js = same_both_ways(&path, b"", true);
    assert!(js.status.success(), "{}", text(&js.stderr));
    assert_eq!(
        text(&js.stdout),
        "5\n9007199254740991\ntoo big\n-9007199254740991\nout of range\n"
    );
}

/// Arrays are version arrays in JS (docs/proposals/arrays.md §4.3): an old
/// version reads as it was after newer ones have changed the buffer, whether
/// it was left by `set`, `push` or `pop`, and however far it is from the
/// newest (2,000 versions, read oldest first, then alternately the two ends).
/// The machine copies each shared array, and says so on standard error, so
/// only the output is compared.
#[test]
fn old_array_versions_read_as_they_were() {
    let path = source_file(
        "array-versions.sw",
        r#"
import Std (Array, List, Nat, Option, Text)

--| Each version of an array as it grows, newest first: each sets one more
--| element, then pushes.
def versions (n: Nat): List (Array Nat) :=
  (List.range 0 n).foldLeft [Array.replicate (count := 3) 0] (versions i =>
    match versions with
      | [newest, ..older] => [(newest.set i (i + 1)).push i, newest, ..older]
      | [] => [])

def show (array: Array Nat): Text := "${array.toList}"

def main(): {IO} () :=
  let a := [1, 2, 3].toArray
  let b := a.set 0 10
  let c := b.push 4
  let d := a.set 2 30
  IO.print "${show a} ${show b} ${show c} ${show d} ${c.size} ${a.size}"
  match c.pop with
    | Some (rest, x) => IO.print "${show rest} ${x} ${show c} ${show (b.set 5 1)} ${show b}"
    | None => IO.print "none"
  match b.pop with
    | Some (rest, x) => IO.print "${show rest} ${x} ${show (rest.push 7)} ${show b} ${show c}"
    | None => IO.print "none"
  let empty: Array Nat := Array.empty
  IO.print "${show (empty.push 1)} ${show (empty.push 2)} ${show empty} ${empty.pop.isSome}"
  let all := versions 2000
  let oldest := all.reverse
  IO.print "${oldest.map (version => version.size) |> .sum}"
  IO.print "${oldest.map (version => version.getOr 5 0 + version.getOr 1999 0) |> .sum}"
  IO.print "${all.zip oldest |> .map (pair => pair.fst.getOr 1 0 + pair.snd.getOr 1 9) |> .sum}"
"#,
    );
    let js = same_both_ways(&path, b"", false);
    assert!(js.status.success(), "{}", text(&js.stderr));
    assert!(
        text(&js.stdout).starts_with(
            "[1, 2, 3] [10, 2, 3] [10, 2, 3, 4] [1, 2, 30] 4 3\n\
             [10, 2, 3] 4 [10, 2, 3, 4] [10, 2, 3] [10, 2, 3]\n\
             [10, 2] 3 [10, 2, 7] [10, 2, 3] [10, 2, 3, 4]\n\
             [1] [2] [] False\n"
        ),
        "{}",
        text(&js.stdout)
    );
}

/// A loop of 100,000 `set`s on one array is O(1) a step under `--js` too:
/// on the list definitions it took hours.
#[test]
fn a_hundred_thousand_array_sets_run_quickly() {
    let path = source_file(
        "array-sets.sw",
        r#"
import Std (Array, List, Nat)

def main(): {IO} () :=
  let filled := (List.range 0 100000).foldLeft (Array.replicate (count := 100000) 0) (array i => array.set i (i * 3))
  IO.print "${filled.getOr 99999 0} ${filled.size} ${filled.getOr 100000 7}"
"#,
    );
    let started = std::time::Instant::now();
    let js = run(&path, true, b"");
    let took = started.elapsed();
    assert!(js.status.success(), "{}", text(&js.stderr));
    assert_eq!(text(&js.stdout), "299997 100000 7\n");
    assert!(took.as_secs() < 60, "took {took:?}");
}

/// D922: the arguments supplied before the erased parameter are computed
/// once, outside the adapter closure, not on every call of it. Purity hides
/// this from the output, so this checks the generated JS: `slow n` is the
/// argument of a binding wrapped around the closure, and is not inside it.
/// `tagged` adds 1 so that it isn't `Nat.add` at run time, and its calls
/// stay calls of it.
#[test]
fn supplied_arguments_of_an_adapter_are_computed_once() {
    let path = source_file(
        "once.sw",
        r#"
import Std (Nat)

def slow (n: Nat): Nat := n * n * n
def tagged (k: Nat) (a: Type) (n: Nat): Nat := k + n + 1
def app2 (f: Type -> Nat -> Nat): Nat := f Nat 41

export def total (n: Nat): Nat := app2 (tagged (slow n))
"#,
    );
    let out = path.parent().unwrap().join("once-out");
    let built = Command::new(env!("CARGO_BIN_EXE_stitchwort"))
        .args(["build", "--js", "--cache-dir", CACHE, "-o"])
        .arg(&out)
        .arg(&path)
        .output()
        .expect("run stitchwort build");
    assert!(built.status.success(), "{}", text(&built.stderr));
    let js = std::fs::read_to_string(out.join("once.js")).expect("read once.js");
    let line = js
        .lines()
        .find(|l| l.starts_with("const $Main$dtotal"))
        .expect("total is generated");
    assert!(
        line.ends_with(")($Main$dslow(v0)));"),
        "the argument isn't bound outside the closure: {line}"
    );
    assert_eq!(line.matches("$Main$dslow(").count(), 1, "{line}");
    assert!(line.contains("$Main$dtagged($s0, $p2)"), "{line}");
}

/// D1173: a definition with two or more runtime parameters takes them in
/// one call, so every other use goes through a closure: partial application
/// (with and without erased parameters left), over-application of a
/// definition whose result is a function, a native used as a value, a
/// definition passed as a value (made once, `f$c`), recursion and mutual
/// recursion. The output is the reference evaluator's.
#[test]
fn uncurried_definitions_work_every_way_they_are_used() {
    let path = source_file(
        "uncurried.sw",
        r#"
import Std (Nat, List)

def add3 (a: Nat) (b: Nat) (c: Nat): Nat := a * 100 + b * 10 + c
def adder (a: Nat) (b: Nat): Nat -> Nat := add3 a b
def withType (a: Nat) (t: Type) (b: Nat): Nat := a * 10 + b
def twice (f: Nat -> Nat) (x: Nat): Nat := f (f x)
def apply3 (f: Nat -> Nat -> Nat -> Nat): Nat := f 1 2 3
def applyT (f: Nat -> Type -> Nat -> Nat): Nat := f 4 Nat 5
def sumTo (acc: Nat): Nat -> Nat
  | 0 => acc
  | Succ m => sumTo (acc + Succ m) m
def isEven (k: Nat): Nat -> Nat
  | 0 => k
  | Succ m => isOdd (k + 1) m
def isOdd (k: Nat): Nat -> Nat
  | 0 => k * 1000
  | Succ m => isEven (k + 1) m

def main () : {IO} () :=
  IO.print (Nat.toText (add3 1 2 3))
  IO.print (Nat.toText (twice (add3 1 2) 3))
  IO.print (Nat.toText (twice (add3 0 (1 + 1)) 3))
  IO.print (Nat.toText (adder 1 2 3))
  IO.print (Nat.toText (twice (adder 0 0) 7))
  IO.print (Nat.toText (apply3 add3))
  IO.print (Nat.toText (applyT withType))
  IO.print (Nat.toText (twice (withType 3 Nat) 4))
  IO.print (Nat.toText (List.sum (List.zipWith [1, 2] [30, 40] Nat.add)))
  IO.print (Nat.toText (List.sum (List.map [4, 5] (add3 1 2))))
  IO.print (Nat.toText (sumTo 0 100000))
  IO.print (Nat.toText (isEven 0 7))
"#,
    );
    let js = same_both_ways(&path, b"", true);
    assert!(js.status.success(), "{}", text(&js.stderr));
    assert_eq!(
        text(&js.stdout),
        "123\n243\n43\n123\n7\n123\n45\n64\n73\n249\n5000050000\n7000\n"
    );
}

/// D922 (test A0): a definition with type or proof parameters, used as a
/// value, is called by code that knows only its type, which passes those
/// arguments too. The output is what the reference evaluator prints (checked
/// in `run_reference.rs`, which has the same program).
#[test]
fn functions_with_erased_parameters_work_as_values() {
    let path = source_file(
        "erased_params.sw",
        r#"
import Std (Nat, List)

def seven (a: Type): Nat := 7
def pick (a: Type) (n: Nat): Nat := n + 1
def pickLate (n: Nat) (a: Type): Nat := n + 2
def withProof (n: Nat) (h: n = n) (m: Nat): Nat := n + m
def mid (n: Nat) (a: Type) (m: Nat): Nat := n * 10 + m
def proofOnly (n: Nat) (h: n = n): Nat := n + 100
def tag2 (k: Nat) (j: Nat) (a: Type) (n: Nat): Nat := k * 100 + j * 10 + n

def app (f: Type -> Nat): Nat := f Nat
def app2 (f: Type -> Nat -> Nat): Nat := f Nat 41
def app2Late (f: Nat -> Type -> Nat): Nat := f 40 Nat
def app3 (f: Nat -> Nat): Nat := f 41
def appProof (f: (n: Nat) -> n = n -> Nat -> Nat): Nat := f 5 byComputing 6
def appMid (f: Nat -> Type -> Nat -> Nat): Nat := f 4 Nat 2

type Box = { run: (n: Nat) -> n = n -> Nat }

def main () : {IO} () :=
  IO.print (Nat.toText (app seven))
  IO.print (Nat.toText (app2 pick))
  IO.print (Nat.toText (app2Late pickLate))
  IO.print (Nat.toText (appProof withProof))
  IO.print (Nat.toText (appMid mid))
  IO.print (Nat.toText (app (a => 8)))
  IO.print (Nat.toText (app2 (a n => n + 3)))
  IO.print (Nat.toText (app3 (pick Nat)))
  IO.print (Nat.toText (app3 (withProof 4 byComputing)))
  IO.print (Nat.toText (({ run = proofOnly }: Box).run 9 byComputing))
  IO.print (Nat.toText (List.sum (List.map [proofOnly, proofOnly] (f => f 2 byComputing))))
  IO.print (Nat.toText (app2 (tag2 (1 + 1) (2 + 1))))
"#,
    );
    let js = same_both_ways(&path, b"", true);
    assert!(js.status.success(), "{}", text(&js.stderr));
    assert_eq!(
        text(&js.stdout),
        "7\n42\n42\n11\n42\n8\n44\n42\n45\n109\n204\n271\n"
    );
}

/// An unhandled `Fail` in `main` (docs/proposals/errors.md §3.5): `run` and
/// `run --js` prints what came before, then `error: <msg>` on
/// standard error, and exit with 1; a `main` that doesn't fail exits with 0.
#[test]
fn an_unhandled_failure_is_reported_alike() {
    let pure = source_file(
        "fail-only.sw",
        "import Std (Fail)\n\ndef main(): {Fail} () := Fail.fail \"nothing to do\"\n",
    );
    let cases = [
        (
            examples().join("main-fail.sw"),
            "reading the numbers\n",
            "error: expected a whole number, got 'x3'\n",
            1,
        ),
        (
            examples().join("main-fail-ok.sw"),
            "reading the numbers\ntotal 6\n",
            "",
            0,
        ),
        (pure.clone(), "", "error: nothing to do\n", 1),
    ];
    for (path, stdout, stderr, code) in cases {
        let js = same_both_ways(&path, b"", true);
        assert_eq!(text(&js.stdout), stdout, "{}", path.display());
        assert_eq!(text(&js.stderr), stderr, "{}", path.display());
        assert_eq!(js.status.code(), Some(code), "{}", path.display());
    }
}

/// The runner steps computations with the effect runtime's loop
/// (docs/proposals/effect-runtime.md §9.3, stage 4a): an `IO` operation on
/// every element of an effectful `map`, so each crosses as many pending
/// `bind`s as there are elements left, and a `Fail` handler it's forwarded
/// through. Before stage 4a this was quadratic (16,000 elements took
/// seconds); a million now take about a second, on the machine too (since stage
/// 4b). Checked both ways on a short list and on the long one.
#[test]
fn io_across_many_binds_runs_in_linear_time() {
    let source = |count: usize| {
        format!(
            r#"
import Std (Fail, List, Nat, Result, Text)

def echo (x: Nat): {{IO, Fail}} Nat :=
  IO.print (Nat.toText x)
  if x < 100000000 then x else Fail.fail "too big"

def main(): {{IO}} () :=
  match Fail.toResult (() => List.map (List.range 0 {count}) echo) with
    | Ok xs => IO.print "total ${{List.sum xs}}"
    | Err message => IO.print message
"#
        )
    };
    let short = source_file("io-short.sw", &source(2_000));
    let js = same_both_ways(&short, b"", true);
    assert!(text(&js.stdout).ends_with("1999\ntotal 1999000\n"));

    let long = source_file("io-long.sw", &source(1_000_000));
    let js = same_both_ways(&long, b"", true);
    assert!(js.status.success(), "{}", text(&js.stderr));
    let stdout = text(&js.stdout);
    assert_eq!(stdout.lines().count(), 1_000_001);
    assert!(stdout.ends_with("999999\ntotal 499999500000\n"));
}

/// `Partial` mixed with other forwarded abilities, deeper than the examples
/// test runs it (`examples/accept/partial-forwarding.sw`, 50 levels there):
/// 2,000 levels of non-tail partial recursion, each printing through
/// handlers that forward `IO`. A million levels are in
/// `crates/cli/tests/running/effect_runtime.rs` (JS) and
/// `crates/rt/tests/it/effect_runtime.rs` (machine).
#[test]
fn partial_with_forwarded_abilities_prints_the_same_both_ways() {
    let js = same_both_ways(&examples().join("partial-forwarding.sw"), b"2000\n", true);
    let stdout = text(&js.stdout);
    assert_eq!(stdout.lines().count(), 2_001);
    assert!(stdout.starts_with("2000\n1999\n"), "{stdout}");
}

/// `Partial` mixed with another ability: a handler inside a partial function
/// (so its carrier is a `Delay`, and the runtime resumes by calling), which
/// forwards `IO` to the runner, between recursion requests that the runner's
/// `Tie` frames answer.
#[test]
fn a_handler_inside_a_partial_function_prints_the_same_both_ways() {
    let path = source_file(
        "partial-forward.sw",
        r#"
import Std (Nat, Text)

ability Env where
  ask: () -> {Env} Nat

def next (n: Nat): Nat := if n % 2 == 0 then n / 2 else 3 * n + 1

def shown (n: Nat): {IO, Env} Nat :=
  IO.print (Nat.toText n)
  Env.ask()

-- Prints each number, asking for the step to add to the count.
def steps: Nat -> {IO, Partial} Nat
  | 1 => 0
  | n =>
    let step :=
      handle shown n with
        | return x => x
        | Env.ask u, k => k 1
    step + steps (next n)

def main(): {IO, Partial} () :=
  IO.print "27 reaches 1 in ${steps 27} steps"
"#,
    );
    let js = same_both_ways(&path, b"", true);
    assert!(
        text(&js.stdout).ends_with("27 reaches 1 in 111 steps\n"),
        "{}",
        text(&js.stdout)
    );
}

/// Calls each of `exports` (a function from `Nat` to `Nat` of the program
/// at `path`) on 100,000 (`stack_safe_everywhere_at`: on `n`). The program's
/// `main` prints the same, one line each, on the machine and with `run --js`; then
/// the module that `build --js` makes is called from a plain Node, with its
/// default stack, and must print that too. (`run --js` hides recursion depth
/// in a worker with a large stack.)
fn stack_safe_everywhere(path: &Path, exports: &[&str]) {
    stack_safe_everywhere_at(path, exports, 100_000);
}

fn stack_safe_everywhere_at(path: &Path, exports: &[&str], n: u64) {
    let js = same_both_ways(path, b"", true);
    assert!(js.status.success(), "{}", text(&js.stderr));
    let expected = text(&js.stdout);
    assert_eq!(expected.lines().count(), exports.len(), "{expected}");

    let stem = path.file_stem().unwrap().to_str().unwrap();
    let out = path.parent().unwrap().join(format!("{stem}-out"));
    let built = Command::new(env!("CARGO_BIN_EXE_stitchwort"))
        .args(["build", "--js", "--cache-dir", CACHE, "-o"])
        .arg(&out)
        .arg(path)
        .output()
        .expect("run stitchwort build");
    assert!(built.status.success(), "{}", text(&built.stderr));
    let script = out.join("call.mjs");
    let names: Vec<String> = exports.iter().map(|name| format!("{name:?}")).collect();
    std::fs::write(
        &script,
        format!(
            "import * as m from \"./{stem}.js\";\nfor (const name of [{}]) {{\n  console.log(String(m[name]({n}n)));\n}}\n",
            names.join(", ")
        ),
    )
    .expect("write call.mjs");
    let node = Command::new("node")
        .arg(&script)
        .output()
        .expect("run `node` (is it on the PATH? `nix develop` provides it)");
    assert!(node.status.success(), "{}", text(&node.stderr));
    assert_eq!(text(&node.stdout), expected);
}

/// The source of a program exporting `defs` (each `name (n: Nat): Nat`),
/// whose `main` prints each one's value at 100,000 (`exports_program_at`: at
/// `n`).
fn exports_program(imports: &str, helpers: &str, defs: &[(&str, &str)]) -> String {
    exports_program_at(imports, helpers, defs, 100_000)
}

fn exports_program_at(imports: &str, helpers: &str, defs: &[(&str, &str)], n: u64) -> String {
    let mut source = format!("import Std ({imports})\n\n{helpers}\n");
    for (name, body) in defs {
        source.push_str(&format!("export def {name} (n: Nat): Nat := {body}\n\n"));
    }
    source.push_str("def main () : {IO} () :=\n");
    for (name, _) in defs {
        source.push_str(&format!("  IO.print (Nat.toText ({name} {n}))\n"));
    }
    source
}

/// Std functions that fold a long list are stack-safe: `Map.indexBy`,
/// `Map.groupBy`, `List.foldRight`, `Map.foldRight` and `Set.foldRight` (once
/// `foldRight`s that recursed once per element), and the `foldLeft` builders
/// `Map.fromListWith`, `Bag.fromList` and `Set.fromList`, on 100,000 elements.
/// A plain Node's default stack overflowed at about 8,000 elements. The machine
/// and JS print the same.
#[test]
fn std_folds_over_long_lists_are_stack_safe() {
    let defs = [
        (
            "indexed",
            "Map.size (Map.indexBy (input n) (x => x % 1000))",
        ),
        (
            "indexedFirst",
            "Map.getOr (Map.map (Map.indexBy (input n) (x => x % 1000)) (x => x)) 7 0",
        ),
        (
            "grouped",
            "List.foldLeft (Map.getOr (Map.map (Map.groupBy (input n) (x => x % 10)) (group => group.toList)) 3 []) 0 (acc x => acc * 3 + x) % 1000003",
        ),
        (
            "summed",
            "Map.size (Map.fromListWith (List.map (input n) (x => (x % 500, x))) (a b => a + b))",
        ),
        ("setSize", "Set.size (Set.fromList (input n))"),
        (
            "counted",
            "Bag.count (Bag.fromList (List.map (input n) (x => x % 7))) 3",
        ),
        ("listRight", "List.foldRight (input n) 0 (x acc => x + acc)"),
        (
            "mapRight",
            "Map.foldRight (Map.indexBy (input n) (x => x)) 0 (k v acc => v + acc)",
        ),
        (
            "setRight",
            "Set.foldRight (Set.fromList (input n)) 0 (k acc => k + acc)",
        ),
    ];
    let source = exports_program(
        "Bag, IO, List, Map, Nat, Set",
        "def input (n: Nat): List Nat := List.range 0 n\n",
        &defs,
    );
    let names: Vec<&str> = defs.iter().map(|(name, _)| *name).collect();
    stack_safe_everywhere(&source_file("folds.sw", &source), &names);
}

/// Std list functions that recursed once per element, on 100,000 elements,
/// on the machine, with `run --js`, and from a plain Node, whose default stack
/// overflowed at 2,000 to 11,000 elements. The JS backend makes loops of
/// calls modulo addition (`List.length`'s `Succ (List.length xs)`,
/// `List.occurrences`, `List.indexOf`) and modulo append (`List.concat`'s
/// `List.append xs (List.concat xss)`, `List.concatMap`): with them
/// `List.flatMap`, `List.cross`, `List.padRight`, `List.dropRight`,
/// `List.transpose`, `Text.repeat`, `Text.padRight` and `Vec.fromList`,
/// which use them. `List.maxLength` and `List.splitGroups` (so
/// `List.transposeFill` and `List.splitBy`) are right folds, `Text.words` a
/// loop over the reversed characters, `List.mapAccumLeft` a loop with an
/// accumulator, `List.unzip` two maps, `List.span` `takeWhile` and
/// `dropWhile`, and `Vec.ofList` checks the length, then `Vec.fromListN`.
#[test]
fn std_list_functions_over_long_lists_are_stack_safe() {
    let defs = [
        ("length", "List.length (input n)"),
        ("indexOf", "List.indexOf (input n) n"),
        (
            "occurrences",
            "List.occurrences (input n) (x => x % 3 == 0)",
        ),
        (
            "concat",
            "size (List.concat (List.map (input n) (x => [x, x])))",
        ),
        ("concatMap", "size (List.concatMap (input n) (x => [x]))"),
        ("flatMap", "List.sum (List.flatMap (input n) (x => [x, 1]))"),
        ("cross", "size (List.cross (input n) [1, 2])"),
        ("padRight", "size (List.padRight (input n) (n + 5) 0)"),
        ("dropRight", "List.sum (List.dropRight (input n) 3)"),
        ("transpose", "size (List.transpose [input n, input n])"),
        (
            "transposeFill",
            "size (List.transposeFill (List.map (input n) (x => [x])) 0)",
        ),
        (
            "maxLength",
            "List.maxLength (List.map (input n) (x => List.replicate (x % 5) x))",
        ),
        (
            "splitBy",
            "size (List.splitBy (input n) (x => x % 10 == 0))",
        ),
        (
            "mapAccumLeft",
            "List.sum (Pair.snd (List.mapAccumLeft (input n) 0 (s x => (s + x, s % 7))))",
        ),
        (
            "unzip",
            "List.sum (Pair.snd (List.unzip (List.map (input n) (x => (x, x % 3)))))",
        ),
        (
            "span",
            "size (Pair.fst (List.span (input n) (x => x < n - 2)))",
        ),
        (
            "words",
            "size (Text.words (Text.fromList (List.map (input n) (i => if i % 10 == 9 then ' ' else 'a'))))",
        ),
        ("repeat", "Text.length (Text.repeat \"ab\" n)"),
        (
            "textPadRight",
            "Text.length (Text.padRight (Text.repeat \"a\" n) (n + n) 'x')",
        ),
        ("vecFromList", "Vec.sum (Vec.fromList (input n))"),
        (
            "vecOfList",
            "Option.getOrElse (Option.map (Vec.ofList n (input n)) Vec.sum) 0",
        ),
    ];
    let source = exports_program(
        "IO, List, Nat, Option, Pair, Text, Vec",
        "def input (n: Nat): List Nat := List.range 0 n\n\n\
         def size (xs: List a): Nat := List.foldLeft xs 0 (count x => count + 1)\n",
        &defs,
    );
    let names: Vec<&str> = defs.iter().map(|(name, _)| *name).collect();
    stack_safe_everywhere(&source_file("lists.sw", &source), &names);
}

/// `List.unique` (SW-454) is a loop with a `Set` of what it has seen: on
/// 1,000,000 elements, 100,000 of them different, on the machine, with `run --js`
/// and from a plain Node. The fold over the result depends on its order, so
/// the backends must agree on which occurrence each keeps.
#[test]
fn std_unique_over_a_million_elements_is_stack_safe() {
    let defs = [(
        "distinctFold",
        "List.foldLeft (List.unique (List.map (List.range 0 n) (x => (x * 7) % 100000))) 0 (acc x => (acc * 31 + x) % 1000003)",
    )];
    let source = exports_program_at("IO, List, Nat", "", &defs, 1_000_000);
    stack_safe_everywhere_at(
        &source_file("distinct.sw", &source),
        &["distinctFold"],
        1_000_000,
    );
}

/// `Result.traverse` and `Vec.traverseOption` (SW-460) are loops that stop at
/// the first failure: on 1,000,000 elements, all succeeding and failing at
/// the last, on the machine, with `run --js` and from a plain Node, whose default
/// stack overflowed on the recursive forms.
#[test]
fn std_traversals_over_a_million_elements_are_stack_safe() {
    let defs = [
        (
            "traverseOk",
            "Result.getOrElse (Result.map (Result.traverse (List.range 0 n) (x => if x < n then Ok (x % 7) else Err \"big\")) List.sum) 0",
        ),
        (
            "traverseErr",
            "Text.length (Result.errorOrElse (Result.traverse (List.range 0 n) (x => if x + 1 < n then Ok x else Err (Nat.toText x))) \"none\")",
        ),
        (
            "traverseOption",
            "Option.getOrElse (Option.map (Vec.traverseOption (Vec.fromList (List.range 0 n)) (x => if x < n then Some (x % 7) else None)) Vec.sum) 0",
        ),
        (
            "traverseOptionNone",
            "Option.getOrElse (Option.map (Vec.traverseOption (Vec.fromList (List.range 0 n)) (x => if x + 1 < n then Some x else None)) Vec.sum) 7",
        ),
    ];
    let source = exports_program_at(
        "IO, List, Nat, Option, Result, Text, Vec",
        "",
        &defs,
        1_000_000,
    );
    let names: Vec<&str> = defs.iter().map(|(name, _)| *name).collect();
    stack_safe_everywhere_at(&source_file("traversals.sw", &source), &names, 1_000_000);
}

/// `List.flatMap`, with a pure callback and with a `Fail` one, and the
/// `List.concat` under it, on 1,000,000 elements (two million in the
/// result), on the machine, with `run --js` and from a plain Node
/// (docs/proposals/effect-polymorphic-list.md §3). The results are folded
/// with loops, so only `flatMap` itself is measured.
#[test]
fn std_flat_map_over_a_million_elements_is_stack_safe() {
    let defs = [
        (
            "flatMapped",
            "List.sum (List.flatMap (List.range 0 n) (x => [x, x]))",
        ),
        (
            "flatMappedSize",
            "size (List.flatMap (List.range 0 n) (x => [x, 1]))",
        ),
        (
            "concatenated",
            "size (List.concat (List.map (List.range 0 n) (x => [x, x])))",
        ),
        (
            "flatMappedFail",
            "Result.getOrElse (Result.map (Fail.toResult (() => List.flatMap (List.range 0 n) checked)) List.sum) 0",
        ),
    ];
    let source = exports_program_at(
        "Fail, IO, List, Nat, Result",
        "def size (xs: List a): Nat := List.foldLeft xs 0 (count x => count + 1)\n\n\
         def checked (x: Nat): {Fail} (List Nat) := if x > 1000000000 then Fail.fail \"too big\" else [x, 1]\n",
        &defs,
        1_000_000,
    );
    let names: Vec<&str> = defs.iter().map(|(name, _)| *name).collect();
    stack_safe_everywhere_at(&source_file("flat-map.sw", &source), &names, 1_000_000);
}

/// A loop marked `@[tailrec]` that performs operations in a `match` lifted out
/// of it only runs, and takes no stack per turn (SW-9244: it was refused with an
/// internal error).
#[test]
fn a_loop_that_performs_operations_in_an_arm_runs() {
    let path = source_file(
        "loop.sw",
        r#"
import Std (IO, List, Nat, Option, State)

@[tailrec]
def drain (limit: Nat): (fuel: Nat) → {State Nat} Nat
  | Zero => 0
  | Succ fuel =>
    let late := limit + 1
    match (if fuel == 0 then Some 1 else None) with
      | Some read => read + late
      | None =>
        let now := State.get ()
        if limit ≤ now then late
        else
          State.put (now + 1)
          drain limit fuel

def main (): {IO} () :=
  let args := IO.args ()
  let (after, n) := State.run 0 (() => drain 1000000 (300000 + args.length))
  IO.print "${after} ${n}"
"#,
    );
    let js = run(&path, true, b"");
    assert!(js.status.success(), "{}", text(&js.stderr));
    assert_eq!(text(&js.stdout), "299999 1000002\n");
}

/// The last segment of the name of each definition marked `@[tailrec]` in
/// the `.sw` files under `dir`: the first line after it that isn't another
/// attribute starts with `def` (or `private def`) and the name.
fn tailrec_names_in(dir: &Path, names: &mut Vec<String>) {
    let mut entries: Vec<PathBuf> = std::fs::read_dir(dir)
        .expect("read std folder")
        .map(|entry| entry.expect("read std folder").path())
        .collect();
    entries.sort();
    for path in entries {
        if path.is_dir() {
            tailrec_names_in(&path, names);
        } else if path.extension().is_some_and(|ext| ext == "sw") {
            let source = std::fs::read_to_string(&path).expect("read std file");
            let mut lines = source.lines();
            while let Some(line) = lines.next() {
                if line.trim() != "@[tailrec]" {
                    continue;
                }
                let declaration = lines
                    .by_ref()
                    .find(|line| !line.trim_start().starts_with("@["))
                    .unwrap_or_default();
                let name = declaration
                    .trim_start_matches("private ")
                    .strip_prefix("def ")
                    .and_then(|rest| rest.split([' ', ':']).next())
                    .unwrap_or_else(|| {
                        panic!("{}: `@[tailrec]` before `{declaration}`", path.display())
                    });
                names.push(name.rsplit('.').next().unwrap().to_string());
            }
        }
    }
}

/// Every `@[tailrec]` definition in std becomes a loop in JavaScript, in
/// its empty-row variant too where it has one (SW-5465: SW-5464's
/// `Result.traverseLoop` variant went unlooped for a day, unnoticed). The
/// backend's own check refuses with an internal error when it can't loop a
/// marked definition, so `dev js-tailrec`, which generates JavaScript for
/// each of them as if the program called it, succeeding is the test. The
/// list comes from the library, and it is compared with the `@[tailrec]`
/// lines in std's source, so a definition the command skipped (erased, or
/// not loaded) fails here, and a new one is covered without an edit.
///
/// Native code has no equivalent check: nothing in `crates/native` or
/// `crates/rt` reads `tailrec`.
#[test]
fn every_std_tailrec_definition_loops_in_javascript() {
    let output = Command::new(env!("CARGO_BIN_EXE_stitchwort"))
        .args(["dev", "js-tailrec"])
        .output()
        .expect("run stitchwort dev js-tailrec");
    assert!(output.status.success(), "{}", text(&output.stderr));
    let mut compiled: Vec<String> = text(&output.stdout)
        .lines()
        .map(|path| path.rsplit('.').next().unwrap().to_string())
        .collect();
    let mut in_source = Vec::new();
    tailrec_names_in(
        &Path::new(env!("CARGO_MANIFEST_DIR")).join("../elab/src/std"),
        &mut in_source,
    );
    assert!(
        in_source.len() > 90,
        "found only {} in source",
        in_source.len()
    );
    compiled.sort();
    in_source.sort();
    assert_eq!(compiled, in_source);
}

/// `IO.randomSeed` gives a fresh 64-bit number each run under Node.
#[test]
fn the_random_seed_is_fresh_each_run() {
    let path = source_file(
        "seed.sw",
        "import Std (IO, Nat)\ndef main () : {IO} () := IO.print (Nat.toText (IO.randomSeed ()))\n",
    );
    let seeds: Vec<u64> = (0..3)
        .map(|_| {
            let output = run(&path, true, b"");
            assert!(output.status.success(), "{}", text(&output.stderr));
            text(&output.stdout)
                .trim()
                .parse()
                .expect("a 64-bit number")
        })
        .collect();
    assert!(seeds[0] != seeds[1] || seeds[1] != seeds[2], "{seeds:?}");
}

/// `IO.args` gives the arguments after `--` under Node.
#[test]
fn the_arguments_after_a_double_dash_are_the_programs() {
    let path = source_file(
        "args.sw",
        "import Std (IO, List, Text)\ndef main () : {IO} () := IO.print (Text.joinWith (IO.args ()) \"|\")\n",
    );
    let output = Command::new(env!("CARGO_BIN_EXE_stitchwort"))
        .args(["run", "--cache-dir", CACHE, "--js"])
        .arg(&path)
        .args(["--", "1", "two words", "--js"])
        .output()
        .expect("run stitchwort");
    assert!(output.status.success(), "{}", text(&output.stderr));
    assert_eq!(text(&output.stdout), "1|two words|--js\n");
}

/// A `main` returning an `ExitStatus` ends with that status under `--js`:
/// the worker passes it in the error file, since 70 to 72 are its own codes.
#[test]
fn a_main_returning_an_exit_status_exits_with_it() {
    let path = examples().join("main-exit-status.sw");
    for (input, code) in [(&b""[..], 3), (b"ok\n", 0), (b"no\n", 1)] {
        let js = same_both_ways(&path, input, true);
        assert_eq!(text(&js.stdout), "checking\n");
        assert_eq!(text(&js.stderr), "");
        assert_eq!(js.status.code(), Some(code));
    }
}

/// In JavaScript, `if h: a ∧ b` runs `b` only if `a` is true, and `a ∨ b`
/// only if `a` is false, whatever `b`'s operands are bound to while it is
/// decided (SW-5160). Native code and the machine do the same
/// (`run::the_right_side_of_a_named_condition_is_skipped`).
///
/// `deep k` recurses `k` deep, so running it for the `k` given would run
/// out of stack.
#[test]
fn the_right_side_of_a_condition_is_skipped() {
    let named = "import Std (List)

def deep (k: Nat): Nat := match k with
  | 0 => 3
  | Succ m => deep m + 1 - 1

def onParameter (n k: Nat): Nat := if h: n = 1 ∧ deep k = 3 then 1 else 0

def usedOften (n k: Nat): Nat := if h: n = deep 2 ∧ deep k ∈ [1, 2, 3] then 1 else 0

def onLet (n k: Nat): Nat :=
  let m := k + n
  if h: n = 1 ∧ deep m ∈ [1, 2, 3] then 1 else 0

def nested (n k: Nat): Nat :=
  let m := k + n
  if h: (n = 0 ∨ deep m ∈ [1, 2, 3]) ∧ ¬(n = 1 ∧ deep m = 3) then 1 else 0

def Guard (n: Nat) (xs: List Nat): Prop := n = 1 ∧ (xs = [3] ∨ xs = [4])

def ownJoin (n k: Nat): Nat := if h: Guard n ([n].map (x => deep (x + k))) ∧ n = 0 then 1 else 0

def main(): {IO} () :=
  let n := IO.readAll().length
  let k := 1000000000
  IO.print \"${onParameter n k} ${usedOften n k} ${onLet n k} ${nested n k} ${ownJoin n k}\"
";
    let path = source_file("skips-named.sw", named);
    let skipped = run(&path, true, b"");
    assert!(skipped.status.success(), "{}", text(&skipped.stderr));
    assert_eq!(text(&skipped.stdout), "0 0 0 1 0\n");
    // Not skipped, it does run out.
    let needed = run(&path, true, b"1");
    assert!(!needed.status.success(), "{}", text(&needed.stdout));

    let unnamed = "def countDown (k: Nat): Nat := match k with
  | 0 => 3
  | Succ m => countDown m

def main(): {IO} () :=
  let n := IO.readAll().length
  if n = 1 ∧ countDown 1000000000000000 = 3 then IO.print \"both\" else IO.print \"skipped\"
";
    let path = source_file("skips-unnamed.sw", unnamed);
    let output = same_both_ways(&path, b"", true);
    assert_eq!(text(&output.stdout), "skipped\n");
}
