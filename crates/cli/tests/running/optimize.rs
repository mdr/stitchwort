//! `stitchwort build --optimize`: clang's native code does what Cranelift's
//! does, at every limit too; and what `build` says when clang won't do.
//! Skipped without clang.

use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

use super::build::{
    CACHE, ECHO, Stalled, have_cc, native_bench, run_executable, stalling_compiler, stitchwort,
    stitchwort_with_env, text, work_dir,
};

#[path = "../../../native/tests/it/tail_shapes.rs"]
mod tail_shapes;

#[path = "../../../native/tests/it/small_numbers.rs"]
mod small_numbers;

#[path = "../../../native/tests/it/inline_numbers.rs"]
mod inline_numbers;

#[path = "../../../native/tests/it/array_matches.rs"]
mod array_matches;

/// Whether there's a clang to test with; if not, says the test is skipped.
pub(super) fn have_clang() -> bool {
    let found = Command::new("clang")
        .arg("--version")
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .status()
        .is_ok_and(|status| status.success());
    if !found {
        eprintln!("skipped: no clang");
    }
    found && have_cc()
}

/// An exit code, standard output and standard error.
type Ran = (Option<i32>, String, String);

/// What `source` does when built by Cranelift, having checked that it does
/// the same built by clang. `env` is set for both builds, which carry their
/// limits.
fn same_as_cranelift(dir: &Path, name: &str, source: &str, env: &[(&str, &str)]) -> Ran {
    let file = format!("{name}.sw");
    std::fs::write(dir.join(&file), source).expect("write the source");
    let [cranelift, clang] = ["--native", "--optimize"].map(|how| {
        let out = format!("{name}{how}");
        let built = stitchwort_with_env(
            dir,
            &["build", &file, how, "--cache-dir", CACHE, "-o", &out],
            b"",
            env,
        );
        assert!(
            built.status.success(),
            "{name} {how}: {}",
            text(&built.stderr)
        );
        let ran = run_executable(&dir.join(&out), b"a line\nanother\n");
        (ran.status.code(), text(&ran.stdout), text(&ran.stderr))
    });
    assert_eq!(cranelift, clang, "{name}, by Cranelift and by clang");
    cranelift
}

/// The steps are counted in a register that clang must leave alone (a
/// variable, on x86-64), so they run out at the same step.
#[test]
fn optimized_code_runs_out_of_steps_at_the_same_step() {
    if !have_clang() {
        return;
    }
    let dir = work_dir("optimize-steps");
    // Two calls a node, and nothing the optimiser turns into a loop.
    let source = r#"import Std (IO, Nat)

type Tree = | Leaf | Node (left: Tree) (right: Tree)

def make: Nat → Tree
  | Zero => Node Leaf Leaf
  | Succ depth => Node (make depth) (make depth)

def Tree.check: Tree → Nat
  | Leaf => 0
  | Node left right => 1 + left.check + right.check

def main(): {IO} () :=
  IO.print "${Nat.pow 2 70}"
  IO.print "${(make 18).check}"
"#;
    let limited =
        |limit| same_as_cranelift(&dir, "trees", source, &[("STITCHWORT_WORK_LIMIT", limit)]);
    let enough = limited("1572865");
    assert_eq!(enough.0, Some(0), "{enough:?}");
    assert_eq!(enough.1, "1180591620717411303424\n524287\n");
    let short = limited("1572864");
    assert_eq!(short.0, Some(2), "{short:?}");
    assert!(short.2.contains("E-RESOURCE"), "{short:?}");
}

/// SW-8052: a native given a count past any memory through a function
/// value ends clang's code out of resources, as it ends Cranelift's, with
/// the lines before it printed.
#[test]
fn optimized_code_ends_a_repeat_past_memory_out_of_resources() {
    if !have_clang() {
        return;
    }
    let dir = work_dir("optimize-repeat-past-memory");
    let ran = same_as_cranelift(&dir, "repeats", crate::run::REPEATS_PAST_MEMORY, &[]);
    assert_eq!((ran.0, &*ran.1), (Some(2), "first line\n2\n"), "{ran:?}");
    assert!(
        ran.2
            .starts_with("[E-RESOURCE] Error: ran out of resources: "),
        "{ran:?}"
    );
}

/// Deep recursion: just inside the frame limit, past it, and failing with
/// `Fail` from deep inside.
#[test]
fn optimized_code_recurses_as_deep_and_stops_at_the_same_depth() {
    if !have_clang() {
        return;
    }
    let dir = work_dir("optimize-depth");
    let program = |depth: u32| {
        format!(
            "import Std (IO, Nat, Fail)\n\n\
             def count: Nat → {{Fail}} Nat\n  \
               | Zero => Fail.fail \"the bottom\"\n  \
               | Succ Zero => 1\n  \
               | Succ n => 2 + count n\n\n\
             def main(): {{IO, Fail}} () := IO.print \"${{count {depth}}}\"\n"
        )
    };
    let low = [("STITCHWORT_NATIVE_FRAMES", "100000")];
    let inside = same_as_cranelift(&dir, "inside", &program(99_000), &low);
    assert_eq!((inside.0, &*inside.1), (Some(0), "197999\n"), "{inside:?}");
    let past = same_as_cranelift(&dir, "past", &program(101_000), &low);
    assert_eq!(past.0, Some(2), "{past:?}");
    assert!(
        past.2.contains("`Main.count` (99999 frames pending)"),
        "{past:?}"
    );
    let failing = program(50_000).replace("| Succ Zero => 1\n  ", "");
    let failed = same_as_cranelift(&dir, "failed", &failing, &low);
    assert_eq!(failed.0, Some(1), "{failed:?}");
    assert!(failed.2.contains("the bottom"), "{failed:?}");
}

/// Three million iterations of each shape on a stack made for a thousand
/// frames: a call that wasn't a tail call would run off its end. Words past
/// the registers go through memory.
#[test]
fn optimized_tail_calls_of_every_shape_take_no_stack() {
    if !have_clang() {
        return;
    }
    let dir = work_dir("optimize-tail");
    for (i, (shape, template)) in tail_shapes::tail_shapes().into_iter().enumerate() {
        let source = template.replace("{N}", "3000000");
        let low = [("STITCHWORT_NATIVE_FRAMES", "1000")];
        let ran = same_as_cranelift(&dir, &format!("shape{i}"), &source, &low);
        assert_eq!(ran.0, Some(0), "{shape}: {ran:?}");
    }
}

/// Numbers at the edges of a word, each operation on every pair.
#[test]
fn optimized_arithmetic_agrees_at_the_edges_of_a_word() {
    if !have_clang() {
        return;
    }
    let (source, expected) = small_numbers::small_numbers();
    let ran = same_as_cranelift(&work_dir("optimize-edges"), "edges", &source, &[]);
    assert_eq!((ran.0, ran.1.trim_end()), (Some(0), expected.trim_end()));
}

/// `Float`s, whose operations clang could join or reorder, and `Int`s, to
/// the bit.
#[test]
fn optimized_inline_numbers_agree_to_the_bit() {
    if !have_clang() {
        return;
    }
    let (source, expected) = inline_numbers::inline_numbers();
    let ran = same_as_cranelift(&work_dir("optimize-inline"), "inline", &source, &[]);
    assert_eq!((ran.0, ran.1.trim_end()), (Some(0), expected.as_str()));
}

/// Array lookups that are matched on, whose bounds check clang can merge with
/// the read's.
#[test]
fn optimized_array_matches_agree() {
    if !have_clang() {
        return;
    }
    let dir = work_dir("optimize-array-matches");
    let ran = same_as_cranelift(&dir, "matches", &array_matches::program(), &[]);
    let expected = array_matches::EXPECTED.trim_end();
    assert_eq!((ran.0, ran.1.trim_end()), (Some(0), expected));
}

/// Large bodies are divided into parts that tail-call each other: here every
/// body is, after each three instructions.
#[test]
fn optimized_bodies_in_small_parts_do_the_same() {
    if !have_clang() {
        return;
    }
    let dir = work_dir("optimize-parts");
    let small = [("STITCHWORT_NATIVE_PARTS", "3")];
    for name in ["closures", "effects", "set_nat"] {
        let source = native_bench(&format!("{name}.sw"));
        let ran = same_as_cranelift(&dir, name, &source, &small);
        assert_eq!(ran.0, Some(0), "{name}: {ran:?}");
    }
}

/// Programs that use a wide range of instructions and the effect runtime.
#[test]
fn optimized_programs_do_what_cranelifts_do() {
    if !have_clang() {
        return;
    }
    let dir = work_dir("optimize-programs");
    macro_rules! examples {
        ($($name:literal),*) => {
            [$(($name, include_str!(concat!("../../../../examples/accept/", $name, ".sw")))),*]
        };
    }
    let examples = examples![
        "main-fail",
        "main-fail-partial-deep",
        "effects-memo-across-lets",
        "int-range",
        "main-exit-status"
    ];
    let of_ours = ["closures", "effects", "micro_tail", "set_nat"]
        .map(|name| (name, native_bench(&format!("{name}.sw"))));
    for (name, source) in examples
        .map(|(name, source)| (name, source.to_string()))
        .into_iter()
        .chain(of_ours)
        .chain([("echo", ECHO.to_string())])
    {
        let ran = same_as_cranelift(&dir, name, &source, &[]);
        assert!(
            !ran.1.is_empty() || !ran.2.is_empty(),
            "{name} said nothing"
        );
    }
}

/// Four hundred arguments, all live across the call: most go through memory,
/// and the frames are too wide for the usual frame limit (each build gives
/// itself the lower one its own frames allow).
#[test]
fn an_optimized_program_with_wide_frames_does_the_same() {
    if !have_clang() {
        return;
    }
    let width = 400;
    let names: Vec<String> = (0..width).map(|i| format!("a{i}")).collect();
    let source = format!(
        "import Std (IO, Nat)\n\n\
         def wide: {}\n  \
           | Zero, {listed} => {}\n  \
           | Succ p, {listed} => a399 + wide p {}\n\n\
         def main(): {{IO}} () := IO.print \"${{wide 3 {}}}\"\n",
        vec!["Nat"; width + 2].join(" → "),
        names.join(" + "),
        names.join(" "),
        (1..=width)
            .map(|n| n.to_string())
            .collect::<Vec<_>>()
            .join(" "),
        listed = names.join(", "),
    );
    let ran = same_as_cranelift(&work_dir("optimize-wide"), "wide", &source, &[]);
    assert_eq!((ran.0, &*ran.1), (Some(0), "81400\n"), "{ran:?}");
}

/// A large loop keeps its registers in variables, in a frame twice as wide
/// as any other's: as there is one of it at most, it isn't counted, and the
/// program may recurse as deep as without it.
#[test]
fn an_optimized_large_loop_leaves_the_recursion_as_deep() {
    if !have_clang() {
        return;
    }
    let mut chain = "Some 3".to_string();
    for i in 0..20 {
        chain = format!(
            "andThen (pick (j % {} != n + {i}) (j + {i})) (x{i} => {chain})",
            i + 2
        );
    }
    let source = format!(
        "import Std (IO, Nat, Option)\n\n\
         def pick (b: Bool) (x: Nat): Option Nat := if b then Some x else None\n\n\
         def andThen (o: Option Nat) (f: Nat → Option Nat): Option Nat := match o with\n  \
           | Some x => f x\n  \
           | None => None\n\n\
         def get (o: Option Nat): Nat := match o with\n  \
           | Some x => x * 3 + 1\n  \
           | None => 7\n\n\
         def loop (i n acc: Nat): Nat := match i with\n  \
           | 0 => acc\n  \
           | Succ j => loop j n (acc + get ({chain}))\n\n\
         def main(): {{IO}} () := IO.print \"${{loop 1000 (IO.readAll().length) 0}}\"\n"
    );
    let dir = work_dir("optimize-large-loop");
    let ran = same_as_cranelift(&dir, "large", &source, &[]);
    assert_eq!(ran.0, Some(0), "{ran:?}");
    let said = verbose(
        &dir,
        &["large.sw", "--cache-dir", CACHE, "-o", "large"],
        &[("STITCHWORT_NATIVE_SIZES", "1")],
    );
    let size = said
        .lines()
        .find(|line| line.contains("size: Main.loop"))
        .expect("the loop's size");
    let instrs = after(size, "instrs=");
    assert!(instrs > 512 && size.contains("file=false"), "{size}");
    let frame = after(&said, "frames of at most ");
    assert!(frame < 2048, "{frame} bytes: {said}");
}

/// The number after `prefix` in `said`.
fn after(said: &str, prefix: &str) -> usize {
    let (_, rest) = said.split_once(prefix).expect(prefix);
    let digits = rest.find(|c: char| !c.is_ascii_digit());
    rest[..digits.unwrap_or(rest.len())]
        .parse()
        .expect("a number")
}

/// `build --optimize --verbose ARGS`: what it said.
fn verbose(dir: &Path, args: &[&str], env: &[(&str, &str)]) -> String {
    let mut all = vec!["build", "--optimize", "--verbose"];
    all.extend_from_slice(args);
    let built = stitchwort_with_env(dir, &all, b"", env);
    assert!(built.status.success(), "{}", text(&built.stderr));
    text(&built.stderr)
}

/// `body` as an executable script in `dir`.
fn script(dir: &Path, name: &str, body: &str) -> PathBuf {
    let path = dir.join(name);
    std::fs::write(&path, format!("#!/bin/sh\n{body}\n")).expect("write the script");
    let mode = std::fs::Permissions::from_mode(0o755);
    std::fs::set_permissions(&path, mode).expect("make it executable");
    path
}

/// Ctrl-C while clang is compiling a part: clang ends, its folder is
/// removed, and an executable built before is left as it was.
#[test]
fn an_interrupted_optimized_build_leaves_nothing_behind() {
    if !have_clang() {
        return;
    }
    let dir = work_dir("optimize-interrupted");
    std::fs::write(dir.join("call.sw"), native_bench("micro_call.sw")).expect("write");
    std::fs::write(dir.join("out"), "an earlier build").expect("write");
    let clang = stalling_compiler(&dir, "stalling-clang", "*\" -c \"*", "clang");
    let flags = ["-o", "out", "--optimize", "--no-cache"];
    let env: [(&str, &Path); 1] = [("STITCHWORT_CLANG", &clang)];
    let build = Stalled::start(&dir, "build", &flags, &env, None);
    build.signal(nix::sys::signal::Signal::SIGINT, true);
    build.ends_by(nix::sys::signal::Signal::SIGINT);
    let out = std::fs::read_to_string(dir.join("out")).expect("read");
    assert_eq!(out, "an earlier build");
}

/// `--verbose` names the clang and its options; a second build compiles no
/// part, and one with another clang or other options does.
#[test]
fn optimized_code_is_kept_for_the_same_clang() {
    if !have_clang() {
        return;
    }
    let dir = work_dir("optimize-cache");
    std::fs::write(dir.join("call.sw"), native_bench("micro_call.sw")).expect("write");
    let args = ["call.sw", "--cache-dir", "cache"];
    let first = verbose(&dir, &args, &[]);
    assert!(first.contains("clang version "), "{first}");
    assert!(first.contains("with -O1 "), "{first}");
    assert!(
        first.contains("parts compiled: 1, from the cache: 0;"),
        "{first}"
    );
    let kept = "parts compiled: 0, from the cache: 1;";
    let second = verbose(&dir, &args, &[]);
    assert!(second.contains(kept), "{second}");
    let ran = run_executable(&dir.join("call"), b"");
    assert_eq!(text(&ran.stdout), "1048576000\n");
    let other = script(&dir, "other-clang", "exec clang \"$@\" -O2");
    let other = [("STITCHWORT_CLANG", other.to_str().expect("a path"))];
    let third = verbose(&dir, &args, &other);
    assert!(third.contains("other-clang ("), "{third}");
    assert!(third.contains("parts compiled: 1,"), "{third}");
    assert!(verbose(&dir, &args, &other).contains(kept));
    let without = verbose(&dir, &["call.sw", "--no-cache"], &[]);
    assert!(without.contains("parts compiled: 1,"), "{without}");
}

/// No clang, or one that can't: an error that says what is missing, and no
/// executable by another way. Without the flag none of it matters.
#[test]
fn without_a_clang_that_will_do_the_build_stops() {
    let dir = work_dir("optimize-no-clang");
    std::fs::write(dir.join("call.sw"), native_bench("micro_call.sw")).expect("write");
    let args = ["build", "call.sw", "--cache-dir", CACHE];
    let refused = |clang: &str| {
        let mut args = args.to_vec();
        args.push("--optimize");
        let built = stitchwort_with_env(&dir, &args, b"", &[("STITCHWORT_CLANG", clang)]);
        assert_eq!(built.status.code(), Some(1), "{}", text(&built.stderr));
        assert!(!dir.join("call").exists(), "an executable was written");
        text(&built.stderr)
    };
    let said = refused("no-such-clang");
    assert!(
        said.starts_with(
            "error: `--optimize` needs clang: there's no `no-such-clang` on the PATH\n  \
             note: install "
        ),
        "{said}"
    );
    assert!(
        said.contains("note: STITCHWORT_CLANG names another clang"),
        "{said}"
    );
    // One that isn't clang: it knows no attribute.
    let fake = script(
        &dir,
        "gcc",
        "echo 'probe.c:9:2: error: no `swiftcall` calling convention' >&2; exit 1",
    );
    let said = refused(fake.to_str().expect("a path"));
    assert!(
        said.contains("it has no `swiftcall` calling convention"),
        "{said}"
    );
    if !have_clang() {
        return;
    }
    // One that would save the step counter with the register beside it.
    if cfg!(target_arch = "aarch64") {
        let saves = script(
            &dir,
            "saves",
            "for a; do shift; [ \"$a\" = -ffixed-x22 ] || set -- \"$@\" \"$a\"; done\nexec clang \"$@\"",
        );
        let said = refused(saves.to_str().expect("a path"));
        assert!(
            said.contains("it uses registers it was told not to"),
            "{said}"
        );
    }
    let none = [("STITCHWORT_CLANG", "no-such-clang")];
    let built = stitchwort_with_env(&dir, &args, b"", &none);
    assert!(built.status.success(), "{}", text(&built.stderr));
}

/// What `--optimize` can't go with is refused by name.
#[test]
fn optimize_is_refused_with_other_ways_of_building() {
    let dir = work_dir("optimize-flags");
    for other in [&["--machine"][..], &["--js"], &["--native", "--pc-map"]] {
        let args = [&["build", "x.sw", "--optimize"], other].concat();
        let refused = stitchwort(&dir, &args, b"");
        assert_eq!(refused.status.code(), Some(2), "{other:?}");
        let said = text(&refused.stderr);
        let named = other.last().expect("a flag");
        assert!(
            said.contains("--optimize") && said.contains(named) && said.contains("cannot be used"),
            "{said}"
        );
    }
}
