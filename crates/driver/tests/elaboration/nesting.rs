//! Deeply nested programs are an `E-RESOURCE` error, never a crash: every
//! pass that recurses over syntax or terms checks it has stack left first
//! (docs/proposals/stack-safe-evaluation.md, step 4).
//!
//! A stack overflow aborts the whole process, so each test runs in a child
//! process (this test binary again, running just that test): a crash shows up
//! as that test failing. They run with the default limits, in test threads
//! (2 MiB of stack).

use std::process::Command;
use std::rc::Rc;
use stitchwort_core::ProofMark;

use stitchwort_core::check as kernel;
use stitchwort_core::hash::def_hash;
use stitchwort_core::{DefId, Limits, ResourceError, Term, pretty};
use stitchwort_driver::driver::{Session, with_stack};
use stitchwort_elab::search::Item;
use stitchwort_syntax::{DEFAULT_STACK, SourceMap, parse_module_within};

/// Set in a child process.
const CHILD: &str = "STITCHWORT_NESTING_CHILD";

/// Measures a test's margin without an edit (SW-8539): a number of KiB is
/// used for every [`guard`], and `find` makes [`isolated`] print the smallest
/// one each test passes with.
const GUARD: &str = "STITCHWORT_NESTING_GUARD";

/// The test called `name` (of this module) again, in a process of its own,
/// with every guard at `kib` if it is given.
fn child(name: &str, kib: Option<usize>) -> std::process::Output {
    let mut command = Command::new(std::env::current_exe().expect("the test binary"));
    command
        .args([
            &format!("nesting::{name}"),
            "--exact",
            "--nocapture",
            "--test-threads=1",
        ])
        .env(CHILD, "1");
    if let Some(kib) = kib {
        command.env(GUARD, kib.to_string());
    }
    command.output().expect("can run the test binary")
}

/// Prints the smallest guard, in KiB, that the test called `name` passes
/// with. The largest tried fits a test's thread (2 MiB) in a release build.
fn find_guard(name: &str) {
    const MOST: usize = 1024;
    let passes = |kib: usize| child(name, Some(kib)).status.success();
    if passes(1) {
        println!("{name}: passes with a guard of 1 KiB, so it sets none");
        return;
    }
    if !passes(MOST) {
        println!("{name}: fails with a guard of {MOST} KiB too");
        return;
    }
    let (mut fails, mut enough) = (1, MOST);
    while enough - fails > 1 {
        let kib = (fails + enough) / 2;
        match passes(kib) {
            true => enough = kib,
            false => fails = kib,
        }
    }
    println!("{name}: needs a guard of {enough} KiB");
}

/// Runs `body` in a child process, as the test called `name` (of this
/// module), and checks it passed. A stack overflow in the child is a failure here.
fn isolated(name: &str, body: impl FnOnce()) {
    if std::env::var_os(CHILD).is_some() {
        body();
        return;
    }
    if std::env::var(GUARD).is_ok_and(|v| v == "find") {
        return find_guard(name);
    }
    let out = child(name, None);
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        out.status.success() && stdout.contains("1 passed"),
        "the child process failed ({}):\n{stdout}\n{stderr}",
        out.status
    );
    // The child's output would otherwise be lost: pass on the lines its test
    // writes (`size …` and `threshold …` with `--nocapture`), without
    // libtest's own lines. libtest prints `running 1 test`, then the test's
    // name followed by ` ... ` with the test's first output on the same line,
    // and at the end a bare `ok` and `test result: …`.
    let prefix = format!("test nesting::{name} ... ");
    for line in stdout.lines() {
        let line = line.strip_prefix(&prefix).unwrap_or(line);
        let libtest = line.is_empty()
            || line == "ok"
            || line.starts_with("running ")
            || line.starts_with("test result:");
        if !libtest {
            println!("{line}");
        }
    }
}

/// A stack guard of `kib` KiB as measured with release frames. Debug frames
/// are about 5 times bigger (measured: 4 times is too little for either
/// test below, 5 just enough), so the same programs need a bigger guard to
/// mean the same thing. 6 times 320 KiB still fits the 2 MiB test thread.
/// [`GUARD`] replaces `kib`.
fn guard(kib: usize) -> usize {
    let set = std::env::var(GUARD).ok().filter(|v| v != "find");
    let kib = set.map_or(kib, |v| v.parse().expect("STITCHWORT_NESTING_GUARD in KiB"));
    release_frames(kib)
}

/// [`guard`] for a test that searches for its own limit, which [`GUARD`]
/// leaves alone.
fn release_frames(kib: usize) -> usize {
    let debug_factor = if cfg!(debug_assertions) { 6 } else { 1 };
    kib * 1024 * debug_factor
}

/// What loading a program gave: the first error's code, if any.
fn first_error(session: &mut Session, name: &str, text: &str) -> Option<&'static str> {
    session.load(name, text).err().and_then(|ds| {
        let error = (ds.iter()).find(|d| d.severity == stitchwort_syntax::Severity::Error)?;
        // Which declaration ran out: it may be one of the library's.
        if std::env::var_os(GUARD).is_some() {
            let shown = stitchwort_driver::render::render(&session.sources, error, false);
            println!("{shown}");
        }
        Some(error.code)
    })
}

/// Finds the smallest `n` for which `program(name, n)` runs out of
/// resources, by doubling and then bisecting: every smaller size checks
/// without errors. Then checks sizes just past it and far past it run out
/// too, rather than crashing. Returns the threshold. Each program is loaded
/// into the same session, under a new `name`.
fn just_past_the_limit(program: impl Fn(&str, usize) -> String) -> usize {
    let mut session = Session::new();
    let mut loads = 0;
    let mut ran_out = |n: usize| {
        loads += 1;
        let name = format!("p{loads}");
        println!("size {n}");
        match first_error(&mut session, &format!("{name}.sw"), &program(&name, n)) {
            None => false,
            Some("E-RESOURCE") => true,
            Some(code) => panic!("size {n}: {code}"),
        }
    };
    let mut hi = 16;
    while !ran_out(hi) {
        hi *= 2;
        assert!(hi < 1 << 24, "never ran out");
    }
    let mut lo = hi / 2;
    while hi - lo > 1 {
        let mid = lo + (hi - lo) / 2;
        if ran_out(mid) {
            hi = mid;
        } else {
            lo = mid;
        }
    }
    for n in [hi + 1, hi + 2, hi + 10, 2 * hi, 10 * hi, 100_000] {
        assert!(ran_out(n), "size {n} checks, but {hi} doesn't");
    }
    println!("threshold {hi}");
    hi
}

fn nested(n: usize, around: &str, inner: &str) -> String {
    format!("{}{inner}{}", around.repeat(n), ")".repeat(n))
}

#[test]
fn nested_applications() {
    isolated("nested_applications", || {
        just_past_the_limit(|x, n| {
            format!(
                "def {x}f (n : Nat) : Nat := n\n\ndef {x} : Nat := {}\n",
                nested(n, &format!("{x}f ("), "0")
            )
        });
    });
}

/// The program `def x : Nat := f (f (… 0))`, `n` levels deep, where each
/// application is checked against a known type.
fn nested_applications_program(n: usize) -> String {
    format!(
        "def f (n : Nat) : Nat := n\n\ndef x : Nat := {}\n",
        nested(n, "f (", "0")
    )
}

/// Whether `n` nested applications check with a stack guard of `bytes`.
fn checks_within(n: usize, bytes: usize) -> bool {
    let mut session = Session::new();
    session.elab.options.limits = Limits {
        stack: bytes,
        ..Limits::default()
    };
    first_error(&mut session, "x.sw", &nested_applications_program(n)).is_none()
}

/// Nested applications checked against a known type (`f (f (… 0))` where a
/// `Nat` is expected) take about 7.8 KiB of stack a level natively (SW-4849;
/// 5.1 at SW-3172, which the test was written for): 30 of them check under
/// the playground's guard of 320 KiB (`crates/web/build.rs`), where the
/// limit is 38 natively. In the playground's WebAssembly, whose frames are
/// smaller (about 2.2 KiB a level), the guard allows 99 levels, in Chrome 158
/// and Firefox 160 alike (SW-4849); 30 is well inside both limits.
#[test]
fn nested_applications_under_the_playground_guard() {
    isolated("nested_applications_under_the_playground_guard", || {
        assert!(
            checks_within(30, guard(320)),
            "30 nested applications no longer check under the playground's guard \
             (SW-4849: 38 did)"
        );
    });
}

/// `2500 * (5 * (m * m))` computes to `5 * (m * m) + (5 * (m * m) + … + 0)`,
/// 2500 levels of sum (`5 * (m * m)` stays folded, but `2500 * …` of a call
/// doesn't). `arithmetic` reads the 1500 copies past `MUL_LEFT_LIMIT`
/// (1000) as a 1500-deep `NAdd t (NAdd t …)` around `1000 * t` (SW-5680),
/// which the kernel checks. The reading (`Quoter::quote`), the kernel's
/// check of the constructors and the termination checker's walk each took
/// a level of the Rust stack per sum, about 2 KiB natively, so AoC 2026
/// day 1's `dayBound` (853 copies, before SW-5634) ran out under the playground's
/// guard (SW-5650); now they loop.
#[test]
fn a_long_sum_in_arithmetic_checks_under_the_playground_guard() {
    isolated(
        "a_long_sum_in_arithmetic_checks_under_the_playground_guard",
        || {
            let mut session = Session::new();
            session.elab.options.limits = Limits {
                stack: guard(320),
                ..Limits::default()
            };
            let program = "theorem t ∀ (m: Nat): m * m ≤ 2500 * (5 * (m * m)) := arithmetic\n";
            assert_eq!(first_error(&mut session, "x.sw", program), None);
        },
    );
}

/// `arithmetic` on a long left-nested sum of one stuck term takes time
/// linear in its length (SW-7068). `mul_left` asks, at each level of
/// `(((0 + h a) + h a) + …)`, whether the sum is copies of its first
/// operand, which is the rest of the sum, and read that back whole each
/// time: 6,000 terms took 28 s (3,000 took 7 s, 12,000 over a minute),
/// and now take about a second. The bound is generous; the quadratic version
/// is far past it.
#[test]
fn arithmetic_on_a_long_stuck_sum_is_not_quadratic() {
    isolated("arithmetic_on_a_long_stuck_sum_is_not_quadratic", || {
        // Room for the parser and the reading of a sum this deep.
        const ROOMY: usize = 256 * 1024 * 1024;
        with_stack(ROOMY, || {
            let mut session = Session::for_stack(ROOMY);
            let sum = vec!["h a"; 6_000].join(" + ");
            let program = format!(
                "theorem t ∀ (h: Nat -> Nat) (a: Nat): 0 + {sum} = {sum} := arithmetic []\n"
            );
            let start = std::time::Instant::now();
            assert_eq!(first_error(&mut session, "x.sw", &program), None);
            let took = start.elapsed();
            assert!(
                took.as_secs() < 10,
                "arithmetic took {took:?} on a 6,000-term sum"
            );
        });
    });
}

/// `match`es on a text nested `depth` deep, each in the first arm of the
/// one around it.
fn nested_text_matches(depth: usize) -> String {
    let mut e = "7".to_string();
    for i in 0..depth {
        e = format!("(match t with | \"a{i}\" => {e} | \"b{i}\" => {i} | _ => 0)");
    }
    format!("def run (n: Nat): Nat :=\n  let t := \"a${{n}}\"\n  {e}\n")
}

/// Every case split refines the whole context, and each level of nested
/// text `match`es binds about a dozen variables and splits about 25
/// times, so refining every variable at every split took steps in the
/// square of the depth: 24.4 million for depth 150's definition, 47.5
/// million for depth 200's (SW-7086, with 3 to 4 million more for the
/// branch equations). A split now skips the variables that can't mention
/// the one split (`Ctx::refined`), most of them: 2.6 million at depth
/// 150, 4.4 million at 200 (5.2 million in some runs). The ceiling, on
/// the whole check, is 1.5 times that and well under the quadratic count.
#[test]
fn nested_text_matches_refine_only_what_can_change() {
    isolated("nested_text_matches_refine_only_what_can_change", || {
        const ROOMY: usize = 256 * 1024 * 1024;
        with_stack(ROOMY, || {
            let mut session = Session::for_stack(ROOMY);
            let before = session.elab.kernel.machine.budget.total_work();
            assert_eq!(
                first_error(&mut session, "x.sw", &nested_text_matches(150)),
                None
            );
            let steps = session.elab.kernel.machine.budget.total_work() - before;
            println!("depth 150: {steps} steps");
            // A debug build's `refine_in` also refines what it skips, to
            // check it, which counts here.
            assert!(
                cfg!(debug_assertions) || steps < 8_000_000,
                "{steps} steps for text matches nested 150 deep"
            );
        });
    });
}

/// A `rewrite` whose left side shows only once calls are unfolded, past an
/// argument (`build x`) whose own unfolding has many calls of the
/// variable but never the left side's head. The step that unfolds only
/// the calls on the path to an occurrence (`unfold_path`) used its 64
/// tries opening `build x`'s calls, found nothing, and the search read the
/// whole goal back unfolded, with `total ys`'s `1000 * (c + 1)` as a sum a
/// thousand deep, which ran out of the playground's guard: AoC 2026 day
/// 9's `solvePart1Deduced`, whose `Board.ofGrid grid` and `totalPrintTime
/// known` were these (SW-6765). Now a call that can't reach the left
/// side's head is kept, and `total ys` stays folded.
#[test]
fn a_rewrite_past_a_busy_argument_keeps_the_rest_folded_under_the_playground_guard() {
    isolated(
        "a_rewrite_past_a_busy_argument_keeps_the_rest_folded_under_the_playground_guard",
        || {
            let mut session = Session::new();
            session.elab.options.limits = Limits {
                stack: guard(320),
                ..Limits::default()
            };
            let calls = vec!["f x"; 80].join(", ");
            let program = format!(
                "opaque def look (xs: List Nat): Option (List Nat) := None\n\n\
                 def f (x: Nat): Nat := x + 1\n\n\
                 def build (x: Nat): List Nat := [{calls}]\n\n\
                 def total (ys: List Nat): Nat := ys.foldLeft 0 (acc c => acc + 1000 * (c + 1))\n\n\
                 def finish (xs: List Nat): Nat := match look xs with\n  \
                 | Some ys => total ys\n  | None => 0\n\n\
                 def run (x: Nat): Nat := finish (build x)\n\n\
                 theorem t ∀ (x: Nat) (ys: List Nat) (h: look (build x) = Some ys): \
                 run x = total ys :=\n  rewrite h\n"
            );
            assert_eq!(first_error(&mut session, "x.sw", &program), None);
        },
    );
}

/// A `rewrite` proving an `∃` whose witness is left to unification, `(_,
/// rewrite h)`: the goal holds the witness's unknown, and so does the
/// motive found as written, which couldn't be type-checked and was thrown
/// away. The usual search then read the goal back unfolded, with `total
/// ys`'s `1000 * (c + 1)` as a sum a thousand deep, and every pass over the
/// proof term (the partial calls' saturation, the occurrence test) recursed
/// through it: past WebKit's guard of 192 KiB, and near the others' 320 KiB.
/// AoC 2026 day 9's `solvePart2Conflict` was this (SW-6774). Now the
/// motive is checked with the unknown as a variable of its type, and kept.
#[test]
fn a_rewrite_under_an_unknown_witness_keeps_the_rest_folded_under_webkits_guard() {
    isolated(
        "a_rewrite_under_an_unknown_witness_keeps_the_rest_folded_under_webkits_guard",
        || {
            let mut session = Session::new();
            session.elab.options.limits = Limits {
                stack: guard(192),
                ..Limits::default()
            };
            let program = "import Std (Fail)\n\n\
                 opaque def look (xs: List Nat): Option (List Nat) := None\n\n\
                 def build (x: Nat): List Nat := [x + 1, x + 2]\n\n\
                 def total (ys: List Nat): Nat := ys.foldLeft 0 (acc c => acc + 1000 * (c + 1))\n\n\
                 def finish (xs: List Nat): {Fail} List Nat := match look xs with\n  \
                 | Some ys => ys\n  | None => Fail.fail \"none\"\n\n\
                 def run (x: Nat): {Fail} Nat :=\n  let ys := finish (build x)\n  total ys\n\n\
                 theorem t ∀ (x: Nat) (h: look (build x) = None): \
                 ∃ (m: Text) => Fail.toResult (() => run x) = Err m :=\n  (_, rewrite h)\n";
            assert_eq!(first_error(&mut session, "x.sw", program), None);
        },
    );
}

/// The native stack a nested application takes, as the difference between
/// the smallest guards that let 30 and 10 levels check, per level. Frames
/// grew from 5.1 KiB a level (SW-3172) to 7.8 (SW-4849) over many small
/// changes, none of which a test noticed until the playground's limit
/// slipped; this pins the figure. If it fails, a recent change made the
/// elaborator's recursion over arguments (`check_arg`, `check_value` and
/// what they inline) use more stack: look at the frame sizes with `task
/// stack:peak` and put the rarer arms out of line, or, if the growth is
/// wanted, raise this limit and `nested_applications_under_the_playground_guard`
/// together with the browser figures remeasured (SW-4849).
#[test]
fn nested_applications_stack_per_level() {
    // The search below tries guards up to 1 MiB (6 MiB in debug builds,
    // see `release_frames`), more than a test thread's 2 MiB: on a thread that has
    // the room, a level that needs more than the guard stops with
    // E-RESOURCE instead of overflowing the thread.
    isolated("nested_applications_stack_per_level", || {
        with_stack(16 * 1024 * 1024, nested_applications_stack_per_level_body);
    });
}

fn nested_applications_stack_per_level_body() {
    {
        // Smallest guard in KiB under which `n` levels check.
        let smallest = |n: usize| {
            let (mut lo, mut hi) = (0, release_frames(1024) / 1024);
            assert!(checks_within(n, hi * 1024), "{n} levels need over 1 MiB");
            while hi - lo > 1 {
                let mid = (lo + hi) / 2;
                if checks_within(n, mid * 1024) {
                    hi = mid;
                } else {
                    lo = mid;
                }
            }
            hi
        };
        let (few, many) = (smallest(10), smallest(30));
        let debug_factor = release_frames(1) / 1024;
        let per_level = (many - few) as f64 / 20.0 / debug_factor as f64;
        println!("stack per level {per_level:.2} KiB ({few} KiB for 10, {many} for 30)");
        assert!(
            per_level < 9.0,
            "nested applications take {per_level:.1} KiB of stack a level (7.8 when SW-4849 \
             measured it; the limit is 9): the playground's 320 KiB guard now allows fewer \
             levels. Find which change made the elaborator's frames bigger (`task stack:peak`), \
             or, if wanted, raise this limit and remeasure the browsers (SW-4849)"
        );
    }
}

/// Two calls of one opaque definition, each 88 levels deep, compared under
/// the playground's guard (SW-3172, SW-3179). The calls are built by
/// evaluation (`up k y` is `f (up k y')`), so checking the program takes no
/// nesting of its own and the depth is all the unifier's: it compares the
/// calls by their arguments, one nested comparison a level.
///
/// Measured in release: 88 levels need 205 KiB of the 320. They needed 313
/// to 327, by how the compiler had split and inlined the crate, while each
/// level stood on `unify_shapes`'s frame of 1.3 KiB (SW-9236); before
/// SW-3172's smaller unifier frames 72 levels passed and 76 ran out.
#[test]
fn nested_calls_of_one_definition_unify_under_the_playground_guard() {
    isolated(
        "nested_calls_of_one_definition_unify_under_the_playground_guard",
        || {
            let mut session = Session::new();
            session.elab.options.limits = Limits {
                stack: guard(320),
                ..Limits::default()
            };
            // `up2` differs from `up` only in a `+ 0` that conversion
            // removes, so the two sides are never the same term.
            let program = "opaque def f (n : Nat) : Nat := n\n\n\
                 def up : Nat -> Nat -> Nat\n  | 0, y => y\n  | Succ k, y => f (up k y)\n\n\
                 def up2 : Nat -> Nat -> Nat\n  | 0, y => y\n  | Succ k, y => f (up2 k (y + 0))\n\n\
                 theorem t (y : Nat) : up 88 y = up2 88 y := byComputing\n";
            assert_eq!(first_error(&mut session, "x.sw", program), None);
        },
    );
}

/// Two chains of calls, 120 deep and exactly alike, compared under
/// WebKit's guard (SW-6785). `up` and `up2` build `f (f (… y))` in an
/// accumulator, as `Nat.iterate` does, so the two sides are calls of
/// different definitions that unfold to chains built apart. Comparing
/// those by their arguments recursed once a level, and ran out here past
/// 40 to 80 levels; AoC 2024 day 22's `part1Correct` did it 2,000 deep (2
/// MiB in the browser). Now alike calls are found by a walk with its own
/// work list ([`stitchwort_core::value::same_value`]).
#[test]
fn alike_chains_of_calls_unify_under_webkits_guard() {
    isolated("alike_chains_of_calls_unify_under_webkits_guard", || {
        let mut session = Session::new();
        session.elab.options.limits = Limits {
            stack: guard(192),
            ..Limits::default()
        };
        let program = "def f (n : Nat) : Nat := n * 3 % 7\n\n\
             def up : Nat -> Nat -> Nat\n  | 0, y => y\n  | Succ k, y => up k (f y)\n\n\
             def up2 : Nat -> Nat -> Nat\n  | 0, y => y\n  | Succ k, y => up2 k (f y)\n\n\
             theorem same (y : Nat) : up 120 y = up 120 y := byComputing\n\n\
             theorem t (y : Nat) : up 120 y = up2 120 y := same y\n";
        assert_eq!(first_error(&mut session, "x.sw", program), None);
    });
}

/// The same two chains, 600 deep: past where the kernel's check of the
/// proof ran out under WebKit's guard (between 160 and 200 levels) when it
/// compared the chains by their arguments, a recursion a level. Now the
/// kernel too finds alike calls by `same_value`'s walk first (SW-6787).
#[test]
fn alike_chains_of_calls_convert_in_the_kernel_under_webkits_guard() {
    isolated(
        "alike_chains_of_calls_convert_in_the_kernel_under_webkits_guard",
        || {
            let mut session = Session::new();
            session.elab.options.limits = Limits {
                stack: guard(192),
                ..Limits::default()
            };
            let program = "def f (n : Nat) : Nat := n * 3 % 7\n\n\
             def up : Nat -> Nat -> Nat\n  | 0, y => y\n  | Succ k, y => up k (f y)\n\n\
             def up2 : Nat -> Nat -> Nat\n  | 0, y => y\n  | Succ k, y => up2 k (f y)\n\n\
             theorem same (y : Nat) : up 600 y = up 600 y := byComputing\n\n\
             theorem t (y : Nat) : up 600 y = up2 600 y := same y\n";
            assert_eq!(first_error(&mut session, "x.sw", program), None);
        },
    );
}

/// Two alike chains of hidden opaque calls over a variable (`step n (step n
/// (… y))`), 300 deep: neutral values, not glued calls, so neither the
/// unifier's nor the kernel's walk for alike calls (SW-6785, SW-6787) saw
/// them, and both compared them by their arguments, a recursion a level,
/// running out under WebKit's guard. Now both find them alike by
/// `same_value`'s walk first (SW-6794).
#[test]
fn alike_chains_of_opaque_calls_convert_under_webkits_guard() {
    isolated(
        "alike_chains_of_opaque_calls_convert_under_webkits_guard",
        || {
            let mut session = Session::new();
            session.elab.options.limits = Limits {
                stack: guard(192),
                ..Limits::default()
            };
            let program = "opaque def step : Nat -> Nat -> Nat\n  | 0, y => y\n  | Succ _, y => Succ y\n\n\
             def up : Nat -> Nat -> Nat -> Nat\n  | 0, n, y => y\n  | Succ k, n, y => up k n (step n y)\n\n\
             def up2 : Nat -> Nat -> Nat -> Nat\n  | 0, n, y => y\n  | Succ k, n, y => up2 k n (step n y)\n\n\
             theorem same (n y : Nat) : up 300 n y = up 300 n y := byComputing\n\n\
             theorem t (n y : Nat) : up 300 n y = up2 300 n y := same n y\n";
            assert_eq!(first_error(&mut session, "x.sw", program), None);
        },
    );
}

#[test]
fn nested_parentheses() {
    isolated("nested_parentheses", || {
        just_past_the_limit(|x, n| format!("def {x} : Nat := {}\n", nested(n, "(", "0")));
    });
}

#[test]
fn nested_functions_and_function_types() {
    isolated("nested_functions_and_function_types", || {
        just_past_the_limit(|x, n| {
            format!(
                "def {x} : {}Nat := {}0\n",
                "Nat -> ".repeat(n),
                "y => ".repeat(n)
            )
        });
    });
}

/// `g()()…`: the parser loops, building a call as deep as the chain is long.
/// Refused for its name, or run out, but never a crash. The stack is a small
/// one, so that a chain that needs more than it has is quick to check.
#[test]
fn long_chains_of_calls() {
    isolated("long_chains_of_calls", || {
        const SMALL: usize = 8 * 1024 * 1024;
        with_stack(SMALL, || {
            let mut session = Session::for_stack(SMALL);
            for n in [100, 10_000, 20_000] {
                let text = format!("def p{n} : Nat := g{}\n", "()".repeat(n));
                let code = first_error(&mut session, &format!("p{n}.sw"), &text);
                assert!(
                    matches!(code, Some("E-RESOURCE" | "E-UNKNOWN-NAME")),
                    "{n}: {code:?}"
                );
            }
        });
    });
}

/// `++` is right-associative: the parser recurses for each one.
#[test]
fn long_appends() {
    isolated("long_appends", || {
        just_past_the_limit(|x, n| {
            format!("def {x} : List Nat := {}\n", vec!["[1]"; n].join(" ++ "))
        });
    });
}

/// `+` is left-associative: the parser loops, building syntax as deep as
/// the sum is long, which the elaborator recurses over.
#[test]
fn long_sums() {
    isolated("long_sums", || {
        just_past_the_limit(|x, n| format!("def {x} : Nat := {}\n", vec!["1"; n].join(" + ")));
    });
}

/// A long left-nested chain that runs out names its length and how to write
/// it without one (SW-2020, D2844).
///
/// Which pass runs out first depends on the build's frame sizes: the parser
/// (and the lowering after it) may run out before the elaborator or kernel,
/// and the parser's error has no chain note. So parse with a roomy stack,
/// then tighten the session's limit before checking: the run-out is after
/// parsing, and the note comes from the elaborator or the kernel (SW-4850).
#[test]
fn long_chain_notes() {
    isolated("long_chain_notes", || {
        // Room for the parser on any build, even with debug frames.
        const ROOMY: usize = 32 * 1024 * 1024;
        with_stack(ROOMY, || {
            for (op, note) in [
                (
                    "+",
                    "this sum has 2,000 terms; write long sums as a list, `[…].sum`",
                ),
                (
                    "*",
                    "this product has 2,000 terms; write long products as a list, `[…].product`",
                ),
                ("-", "this chain has 2,000 terms; split it with `let`"),
            ] {
                let mut session = Session::for_stack(ROOMY);
                let chain = vec!["1"; 2_000].join(&format!(" {op} "));
                let program = format!("def x : Nat := {chain}\n");
                let file = session.sources.add("x.sw", &program);
                let module = parse_module_within(file, &program, session.elab.options.limits.stack)
                    .expect("a long chain parses with room");
                // Tight enough that checking runs out, as it did before.
                session.elab.options.limits.stack = guard(320);
                let errors = session.elab.elaborate_module(&module);
                let e = errors.first().expect("runs out");
                assert_eq!(e.code, "E-RESOURCE", "{op}");
                assert!(
                    e.message.contains("nested too deeply"),
                    "{op}: {}",
                    e.message
                );
                assert_eq!(
                    e.notes.iter().filter(|n| *n == note).count(),
                    1,
                    "{op}: {}\n{:?}",
                    e.message,
                    e.notes
                );
            }
        });
    });
}

/// A block's lines nest: each `let` scopes over the rest.
#[test]
fn long_blocks() {
    isolated("long_blocks", || {
        just_past_the_limit(|x, n| {
            let lines: String = (0..n).map(|i| format!("  let v{i} := {i}\n")).collect();
            format!("def {x} : Nat :=\n{lines}  0\n")
        });
    });
}

/// A block of 2,000 `let`s, each reading the one before, without work
/// cubic or quadratic in its length in two places (SW-2021). The effects
/// pre-pass walks the rest of the block at each `let`, looking up every
/// name in it: each lookup scanned all the names in scope (2,000 lines
/// took 4.3 s, 3,000 took 18 s), and the pre-pass's memo kept the later
/// `let`s' values at every level, though none is asked about again in
/// that context (1 GB for 2,000 lines). The bounds are generous: before,
/// the scans compared billions of names and the memo held millions of
/// answers.
#[test]
fn a_long_block_does_no_scans_of_its_names() {
    isolated("a_long_block_does_no_scans_of_its_names", || {
        const ROOMY: usize = 256 * 1024 * 1024;
        with_stack(ROOMY, || {
            let mut session = Session::for_stack(ROOMY);
            let lines: String = (1..=2_000)
                .map(|i| format!("  let x{i} := x{} + 1\n", i - 1))
                .collect();
            let program = format!("def f (n: Nat): Nat :=\n  let x0 := n\n{lines}  x2000\n");
            stitchwort_elab::work_counts::reset();
            assert_eq!(first_error(&mut session, "x.sw", &program), None);
            let counts = stitchwort_elab::work_counts::counts();
            println!("{counts:?}");
            assert!(counts.scanned < 100_000_000, "{counts:?}");
            assert!(counts.memo_peak < 50_000, "{counts:?}");
        });
    });
}

/// A block of calls each under a handler per ability: the end of the check
/// reads a row unknown's solution back once, not once for each place it
/// occurs (SW-7623). Each reading applies it to every variable in scope,
/// and with 8 abilities and 120 such lines the check took minutes. Before,
/// six more lines read 876 more solutions with 4 abilities and 2,262 with
/// 6: more than twice as many for half as many handlers again.
#[test]
fn rows_under_nested_handlers_are_read_back_once() {
    isolated("rows_under_nested_handlers_are_read_back_once", || {
        let read = |abilities: usize, lines: usize| {
            let mut program = String::from("import Std (Empty, IO, Nat)\n\n");
            for i in 0..abilities {
                program += &format!(
                    "ability E{i} where\n  stop{i}: Nat → {{E{i}}} Empty\n\n\
                     def caught{i} (prog: () → {{E{i} | e}} Nat): {{e}} Nat :=\n\
                     \x20 handle prog() with\n    | return x => x\n    | E{i}.stop{i} n, _ => n\n\n"
                );
            }
            let row: Vec<String> = (0..abilities).map(|i| format!("E{i}")).collect();
            program += &format!(
                "def work (n: Nat): {{{}}} Nat := if n == 3 then Empty.absurd (E0.stop0 n) else n\n\n",
                row.join(", ")
            );
            let call = (0..abilities).fold("work 4".to_string(), |call, i| {
                format!("caught{i} (() => {call})")
            });
            program += "def main(): {IO} () :=\n";
            program += &format!("  IO.print \"${{{call}}}\"\n").repeat(lines);
            let mut session = Session::new();
            stitchwort_elab::work_counts::reset();
            assert_eq!(first_error(&mut session, "x.sw", &program), None);
            stitchwort_elab::work_counts::counts().solutions_read
        };
        // The library is checked too, the same at every size, so only what
        // more lines add is compared.
        let added = |abilities| read(abilities, 8) - read(abilities, 2);
        let (four, six) = (added(4), added(6));
        println!("six more lines: {four} more solutions read with 4 abilities, {six} with 6");
        assert!(four < 200 && six < 300, "{four} then {six}");
    });
}

/// The `[auto]` arguments in a plain `Bool` `if`'s branches that its early
/// check already proves are not searched a second time by the queue: one
/// search each, as under a decided `if` (SW-7008). Before, the early check
/// dropped the proofs it found, so each was searched twice.
#[test]
fn obligations_under_a_bool_if_are_searched_once() {
    isolated("obligations_under_a_bool_if_are_searched_once", || {
        let searched = |uses: usize| {
            let calls: Vec<String> = (0..uses).map(|_| "needs n".to_string()).collect();
            let then = if uses == 0 {
                "0".to_string()
            } else {
                calls.join(" + ")
            };
            let program = format!(
                "def needs (n: Nat) [auto p: 0 < n]: Nat := n\n\
                 def f (n: Nat) (h: 0 < n) (b: Bool): Nat := if b then {then} else 0\n"
            );
            let mut session = Session::new();
            stitchwort_elab::work_counts::reset();
            assert_eq!(first_error(&mut session, "x.sw", &program), None);
            stitchwort_elab::work_counts::counts().searched
        };
        let (none, six) = (searched(0), searched(6));
        println!("{none} searches with no obligation, {six} with six");
        assert_eq!(six - none, 6, "{none} then {six}");
    });
}

/// A tuple of proofs with a mistake in one part, whose body is elaborated
/// again other ways: the parts that checked are left out of those ways
/// (`failed_part.rs`, SW-8233), so each costs what it does in a tuple with
/// no mistake. Each part here has one automatic argument to search for.
#[test]
fn the_parts_beside_a_failed_one_are_elaborated_once() {
    isolated("the_parts_beside_a_failed_one_are_elaborated_once", || {
        let searched = |parts: usize, last: &str, error: Option<&str>| {
            let statement = "0 < 3 ∧ ".repeat(parts);
            let proofs = "positive 3, ".repeat(parts);
            let program = format!(
                "import Std (Bool, Char, Nat)\n\
                 ability Src (t: Type) where\n  next: () → {{Src t}} t\n\
                 def Ph (u: Type) (n: Nat): Prop := n = n\n\
                 theorem ph ∀ (p: () → {{Src t}} a) (n: Nat): Ph t n := byComputing\n\
                 def natSrc(): {{Src Nat}} Nat := Src.next()\n\
                 theorem positive ∀ (n: Nat) [auto p: 0 < n]: 0 < n := p\n\
                 theorem all: {statement}Ph Nat 0 := ({proofs}{last})\n"
            );
            let mut session = Session::new();
            stitchwort_elab::work_counts::reset();
            assert_eq!(first_error(&mut session, "x.sw", &program), error);
            stitchwort_elab::work_counts::counts().searched
        };
        let of_eight = |last: &str, error| searched(9, last, error) - searched(1, last, error);
        let right = of_eight("ph natSrc 0", None);
        let wrong = of_eight("ph natSrc True", Some("E-TYPE-MISMATCH"));
        println!("{right} searches for eight more parts, {wrong} beside a mistake");
        assert_eq!(wrong, right);
    });
}

/// The effects pre-pass, asked about the rest of a block at each `let`,
/// reuses what it found for the rest a binding earlier, so its work is
/// linear in the block's length (SW-7126): blocks of `let`s each reading
/// the one before, and of `let`s read only by the last line. Before, it
/// walked the whole rest again at every `let`: 2,000 lines took about four
/// times the steps of 1,000.
#[test]
fn a_long_block_walks_its_lines_once() {
    isolated("a_long_block_walks_its_lines_once", || {
        const ROOMY: usize = 256 * 1024 * 1024;
        with_stack(ROOMY, || {
            let chained = |n: usize| {
                let lines: String = (1..=n)
                    .map(|i| format!("  let x{i} := x{} ++ \"a\"\n", i - 1))
                    .collect();
                format!("def f (a: Text): Text :=\n  let x0 := a\n{lines}  x{n}\n")
            };
            let read_last = |n: usize| {
                let lines: String = (1..=n)
                    .map(|i| format!("  let x{i} := a ++ \"a\"\n"))
                    .collect();
                let last: Vec<String> = (1..=n).map(|i| format!("x{i}")).collect();
                format!("def f (a: Text): Text :=\n{lines}  {}\n", last.join(" ++ "))
            };
            let walked = |program: String| {
                let mut session = Session::for_stack(ROOMY);
                stitchwort_elab::work_counts::reset();
                assert_eq!(first_error(&mut session, "x.sw", &program), None);
                stitchwort_elab::work_counts::counts().walked
            };
            for (shape, block) in [
                ("chained", &chained as &dyn Fn(usize) -> String),
                ("read last", &read_last),
            ] {
                let (small, large) = (walked(block(1_000)), walked(block(2_000)));
                println!("{shape}: {small} steps for 1,000 lines, {large} for 2,000");
                assert!(large * 2 < small * 5, "{shape}: {small} then {large}");
                // About 11 a line: each line's value is asked about in a
                // few places.
                assert!(large < 20 * 2_000, "{shape}: {large}");
            }
        });
    });
}

/// A numeral `let` near the top of a block (`let n := 3`, whose type is a
/// metavariable until it defaults) doesn't stop the pre-pass reusing what
/// it found for the rest of the block (SW-7134): the walk still takes about
/// 11 steps a line, where it was quadratic past the numeral.
#[test]
fn a_numeral_let_does_not_stop_the_walk_being_reused() {
    isolated("a_numeral_let_does_not_stop_the_walk_being_reused", || {
        const ROOMY: usize = 256 * 1024 * 1024;
        with_stack(ROOMY, || {
            let block = |n: usize| {
                let lines: String = (1..=n)
                    .map(|i| match i % 10 {
                        0 => format!("  let n{i} := 3\n  let x{i} := x{} ++ \"a\"\n", i - 1),
                        _ => format!("  let x{i} := x{} ++ \"a\"\n", i - 1),
                    })
                    .collect();
                format!("def f (a: Text): Text :=\n  let x0 := a\n{lines}  x{n}\n")
            };
            let walked = |program: String| {
                let mut session = Session::for_stack(ROOMY);
                stitchwort_elab::work_counts::reset();
                assert_eq!(first_error(&mut session, "x.sw", &program), None);
                stitchwort_elab::work_counts::counts().walked
            };
            let (small, large) = (walked(block(1_000)), walked(block(2_000)));
            println!("{small} steps for 1,000 lines, {large} for 2,000");
            assert!(large * 2 < small * 5, "{small} then {large}");
            assert!(large < 20 * 2_000, "{large}");
        });
    });
}

/// Each numeral in a text (`"${n}"`) waits for its type until the end of the
/// definition, and each that is settled there has the others asked about
/// again: in a few steps, with no message made (SW-9321). Before, 400 such
/// lines took 3.8 times the steps of 200, 4.4 M.
#[test]
fn numerals_shown_in_a_long_block_are_settled_cheaply() {
    isolated("numerals_shown_in_a_long_block_are_settled_cheaply", || {
        const ROOMY: usize = 256 * 1024 * 1024;
        with_stack(ROOMY, || {
            let block = |n: usize| {
                let lines: String = (1..=n)
                    .map(|i| format!("  let x{i}: Text := \"${{{i}}}\"\n"))
                    .collect();
                format!("def f (a: Text): Text :=\n{lines}  x{n}\n")
            };
            let mut session = Session::for_stack(ROOMY);
            let mark = session.mark();
            let mut steps = |n: usize| {
                let before = session.elab.kernel.machine.budget.total_work();
                assert_eq!(first_error(&mut session, "x.sw", &block(n)), None);
                let taken = session.elab.kernel.machine.budget.total_work() - before;
                session.rewind(&mark);
                taken
            };
            // Once unmeasured, for what the library's first use takes.
            steps(10);
            let (small, large) = (steps(200), steps(400));
            println!("{small} steps for 200 lines, {large} for 400");
            assert!(large < small * 3, "{small} then {large}");
            assert!(large < 1_000_000, "{large}");
        });
    });
}

/// A pattern `let` is a `match` whose alternative holds the rest of the
/// block (docs/proposals/syntax-conveniences.md §5.5), so those nest too.
#[test]
fn long_pattern_blocks() {
    isolated("long_pattern_blocks", || {
        just_past_the_limit(|x, n| {
            let lines: String = (0..n)
                .map(|i| format!("  let (v{i}, w{i}) := (1, {i})\n"))
                .collect();
            format!("def {x} : Nat :=\n{lines}  0\n")
        });
    });
}

/// A block of pattern `let`s, each taking a tuple apart, checks in work
/// linear in its length (SW-6569): the zonk of a `let` evaluated every
/// enclosing `let`'s value to read back its own, a tuple's projection, so
/// 500 lines took four times the work of 250 (1,000 took 29 s). Counted
/// in the values evaluated, which are the same on every run.
#[test]
fn a_long_pattern_block_does_work_linear_in_its_length() {
    isolated(
        "a_long_pattern_block_does_work_linear_in_its_length",
        || {
            const ROOMY: usize = 256 * 1024 * 1024;
            with_stack(ROOMY, || {
                let evaluated = |n: usize| {
                    let lines: String = (0..n)
                        .map(|i| format!("  let (v{i}, w{i}) := (1, {i})\n"))
                        .collect();
                    let mut session = Session::for_stack(ROOMY);
                    stitchwort_elab::work_counts::reset();
                    let program = format!("def main : Nat :=\n{lines}  0\n");
                    assert_eq!(first_error(&mut session, "x.sw", &program), None);
                    stitchwort_elab::work_counts::counts().let_values
                };
                let (small, large) = (evaluated(250), evaluated(500));
                println!("{small} values for 250 lines, {large} for 500");
                assert!(large * 5 < small * 12, "{small} then {large}");
                assert!(large < 10 * 500, "{large}");
            });
        },
    );
}

/// Literals are flat to parse, but would be chains of constructors as deep as
/// they are long once elaborated: a long one is cut into short chains joined
/// by a balanced tree of `append`s, so 100,000 elements check and run
/// (SW-62).
#[test]
fn long_list_literals() {
    isolated("long_list_literals", || {
        let mut session = Session::new();
        if let Err(ds) = session.load("xs.sw", &list_program(100_000)) {
            panic!("{}", ds[0].message);
        }
        let main = session.main().expect("`main` has the right type");
        let mut output = Vec::new();
        session
            .run_main(&main, &mut &b""[..], &mut output)
            .expect("runs");
        assert_eq!(String::from_utf8(output).unwrap(), "100000\n");
    });
}

/// The same under a small stack guard (the playground's is 256 KiB, but its
/// frames are smaller than native ones; see `crates/web/build.rs`), where a
/// single chain of a few hundred elements runs out.
#[test]
fn long_list_literals_with_a_small_guard() {
    isolated("long_list_literals_with_a_small_guard", || {
        let mut session = Session::new();
        session.elab.options.limits = Limits {
            stack: guard(256),
            ..Limits::default()
        };
        if let Err(ds) = session.load("xs.sw", &list_program(100_000)) {
            panic!("{}", ds[0].message);
        }
    });
}

/// A program with a list literal of `n` ones, whose `main` prints its length.
fn list_program(n: usize) -> String {
    format!(
        "import Std (List)\n\ndef xs : List Nat := [{}]\n\ndef main () : {{IO}} () := IO.print (List.length xs).toText\n",
        vec!["1"; n].join(", ")
    )
}

/// A text literal is one compact list in the term however long it is
/// (docs/proposals/compact-text.md, stage 2), so it doesn't nest: four
/// million characters check.
#[test]
fn long_text_literals() {
    isolated("long_text_literals", || {
        let mut session = Session::new();
        let text = format!("def t : Text := \"{}\"\n", "a".repeat(4_000_000));
        assert_eq!(first_error(&mut session, "t.sw", &text), None);
    });
}

/// Only parsed: compiling nested patterns takes time and memory that grow
/// steeply with their depth (TODO.md), long before the stack runs out.
#[test]
fn nested_patterns() {
    isolated("nested_patterns", || {
        let mut sources = SourceMap::new();
        for n in [100, 1_000, 10_000, 100_000] {
            let text = format!(
                "def g : Nat -> Nat\n  | {} => 0\n",
                nested(n, "(Cons _ ", "_")
            );
            let file = sources.add("patterns.sw", &text);
            match parse_module_within(file, &text, DEFAULT_STACK) {
                Ok(_) => assert!(n < 100_000, "{n} parses"),
                Err(ds) => assert_eq!(ds[0].code, "E-RESOURCE", "{n}"),
            }
        }
    });
}

/// A cast under a term nested deeper than the analysis of casts may recurse
/// stops the run like every cast in a program with holes: the analysis
/// gives up, and a cast it hasn't shown to rely on no hole stops (D3820)
/// instead of the walk overflowing the stack. The same cast under a shallow
/// term is shown to rely on none, and doesn't stop.
#[test]
fn casts_under_a_term_too_deep_to_walk_all_stop() {
    isolated("casts_under_a_term_too_deep_to_walk_all_stop", || {
        let mut session = Session::new();
        session
            .load(
                "casts.sw",
                "theorem natIsBool: Nat = Bool := ?\n\n\
                 theorem natIsNat: Nat = Nat := byComputing\n\n\
                 def f (n : Nat) : Nat := n\n\n\
                 export def g (n : Nat) : Nat := n\n",
            )
            .expect("checks");
        let g = &mut session.elab.kernel;
        let find = |g: &stitchwort_core::Kernel, name: &str| {
            DefId(
                g.env
                    .defs()
                    .iter()
                    .position(|d| &**d.name() == name)
                    .unwrap(),
            )
        };
        let (f, natural) = (find(g, "f"), find(g, "natIsNat"));
        let hole = find(g, "natIsBool");
        let id = find(g, "g");
        // `n => f (f (… (J _ n natIsNat)))`: the proof relies on no hole.
        let cast = Term::J(
            Rc::new(Term::Var(0)),
            Rc::new(Term::Var(0)),
            Rc::new(Term::Def(natural)),
            ProofMark::Unknown,
        );
        let mut stops = Vec::new();
        for depth in [3, 100_000] {
            let body = deep_term(Term::Def(f), cast.clone(), depth);
            g.env
                .def_mut_for_tests(id)
                .set_body_unchecked_for_tests(Some(Rc::new(Term::Lam(
                    "n".into(),
                    stitchwort_core::Icit::Explicit,
                    Rc::new(body),
                    ProofMark::Unknown,
                ))));
            let analysis =
                stitchwort_core::cast_stops::CastStops::of(&g.ev(), &[id, hole]).expect("holes");
            stops.push(analysis.stop(&g.ev(), &cast));
        }
        assert_eq!(stops[0], None);
        let stopped = stops[1].expect("the cast stops");
        assert!(g.env.defs()[stopped.0].is_open_goal(), "{stopped:?}");
    });
}

/// `f (f (… x))`, `depth` deep, as a core term.
fn deep_term(f: Term, x: Term, depth: usize) -> Term {
    let mut term = x;
    for _ in 0..depth {
        term = Term::app(f.clone(), term);
    }
    term
}

/// A session with `f : Nat -> Nat` and an export `g : Nat -> Nat`, whose
/// body is then replaced (without checking it) by `n => f (f (… n))`.
fn with_deep_definition(depth: usize) -> (Session, DefId) {
    with_deep_definition_in(Session::new(), depth)
}

/// [`with_deep_definition`] in `session`, which may already be recording
/// navigation: recording has to be on before the file loads to index it.
fn with_deep_definition_in(mut session: Session, depth: usize) -> (Session, DefId) {
    session
        .load(
            "deep.sw",
            "def f (n : Nat) : Nat := n\n\nexport def g (n : Nat) : Nat := n\n",
        )
        .expect("checks");
    let g = &mut session.elab.kernel;
    let f = DefId(
        g.env
            .defs()
            .iter()
            .position(|d| &**d.name() == "f")
            .unwrap(),
    );
    let id = DefId(g.env.defs().len() - 1);
    let body = deep_term(Term::Def(f), Term::Var(0), depth);
    g.env
        .def_mut_for_tests(id)
        .set_body_unchecked_for_tests(Some(Rc::new(Term::Lam(
            "n".into(),
            stitchwort_core::Icit::Explicit,
            Rc::new(body),
            ProofMark::Unknown,
        ))));
    (session, id)
}

/// [`with_deep_definition`], but the deep term is the definition's type
/// `(n : Nat) → f (f (… n)) = n`, installed with its evaluation: the
/// closing search, hashing and the printer all walk a lemma's type.
fn with_deep_type(depth: usize) -> (Session, DefId) {
    let (session, id) = with_deep_definition(1);
    with_deep_type_of(session, id, depth)
}

/// [`with_deep_type`] for definition `id` of `session`.
fn with_deep_type_of(mut session: Session, id: DefId, depth: usize) -> (Session, DefId) {
    let g = &mut session.elab.kernel;
    let f = DefId(
        g.env
            .defs()
            .iter()
            .position(|d| &**d.name() == "f")
            .unwrap(),
    );
    let Term::Pi(_, _, nat, _, _) = g.env.defs()[id.0].ty().strip_loc() else {
        panic!("a function type")
    };
    let nat = nat.clone();
    let deep = deep_term(Term::Def(f), Term::Var(0), depth);
    let eq = Term::Eq(Some(nat.clone()), Rc::new(deep), Rc::new(Term::Var(0)));
    let ty = Term::Pi(
        "n".into(),
        stitchwort_core::Icit::Explicit,
        nat,
        Rc::new(eq),
        ProofMark::Unknown,
    );
    let value = {
        let ev = g.ev();
        let _op = ev.machine.budget.operation(Limits::default());
        stitchwort_core::value::eval(&ev, &[], &ty).expect("evaluates")
    };
    g.env
        .def_mut_for_tests(id)
        .set_type_unchecked_for_tests(ty, value);
    (session, id)
}

/// [`with_deep_type`], recording navigation from the file's load: the
/// definition's deep signature is in the index for a hover.
fn with_navigable_deep_type(depth: usize) -> (Session, DefId) {
    let mut session = Session::new();
    session.elab.enable_navigation();
    let (session, id) = with_deep_definition_in(session, 1);
    with_deep_type_of(session, id, depth)
}

/// A hover's type, as deep as a value is (`Nat.iterate 2000 f x`), is
/// printed only as far as the text it may be (SW-4868): the playground's
/// stack is far smaller than the depth of the term.
#[test]
fn hover_prints_only_what_it_shows() {
    isolated("hover_prints_only_what_it_shows", || {
        let (session, _) = with_deep_definition(1);
        let g = &session.elab.ev();
        let f = DefId(
            g.env
                .defs()
                .iter()
                .position(|d| &**d.name() == "f")
                .unwrap(),
        );
        let deep = deep_term(Term::Def(f), Term::Var(0), 100_000);
        // Natively the stack guard would stop a print that goes this deep
        // too; in the browser it doesn't (the engine's stack is not the
        // one it measures), so the printer's own bound is what keeps it off
        // the end there, and this checks what it shows.
        let text = {
            let _op = g.machine.budget.operation(Limits::default());
            pretty::term_shortened(g, &["x".into()], &deep)
        };
        assert!(text.contains('…'), "{text}");
        assert!(text.chars().count() <= 241, "{}", text.chars().count());
        // A term that fits is written in full.
        let small = deep_term(Term::Def(f), Term::Var(0), 3);
        let _op = g.machine.budget.operation(Limits::default());
        assert_eq!(
            pretty::term_shortened(g, &["x".into()], &small),
            "f (f (f x))"
        );
    });
}

/// A definition's signature, as deep as a value's type is, is printed only
/// as far as a hover shows it too (SW-4874): the header is cut with `…`,
/// not printed at any depth.
#[test]
fn hover_cuts_a_deep_signature() {
    isolated("hover_cuts_a_deep_signature", || {
        let (session, _) = with_navigable_deep_type(100_000);
        let index = session.elab.navigation_index(&|_, _| true);
        let symbol = index
            .symbols
            .iter()
            .find(|s| s.name.rsplit('.').next() == Some("g"))
            .expect("the definition is indexed");
        let header = symbol.header.as_deref().expect("a function's header");
        assert!(header.contains('…'), "{header}");
        assert!(
            header.chars().count() <= 4_001,
            "{}",
            header.chars().count()
        );
    });
}

/// Terms built directly, for the passes after the elaborator: each would
/// otherwise only see what the passes before it could handle.
#[test]
fn deep_terms_in_later_passes() {
    isolated("deep_terms_in_later_passes", || {
        let (session, id) = with_deep_definition(1_000_000);
        let g = &session.elab.ev();
        let body = g.def(id).body().unwrap();
        {
            // An argument that is itself an application is checked in a
            // loop, not a level of the stack (SW-3174), so the kernel
            // takes this depth.
            let _op = g.machine.budget.operation(Limits::default());
            let def = g.def(id);
            let mut cx = kernel::Ctx::new(g, def.span());
            assert!(kernel::check(&mut cx, body, def.ty_value()).is_ok());
        }
        {
            // With a location around each argument, each level is a call of
            // `check` again: the kernel runs out rather than crashing.
            let _op = g.machine.budget.operation(Limits::default());
            let def = g.def(id);
            let Term::Lam(_, _, inner, _) = &**body else {
                panic!("a function")
            };
            let Term::App(f, _, _) = &**inner else {
                panic!("an application")
            };
            let mut located = Term::Var(0);
            for _ in 0..1_000_000 {
                located = Term::app((**f).clone(), Term::Loc(def.span(), Rc::new(located)));
            }
            let located = Term::Lam(
                "n".into(),
                stitchwort_core::Icit::Explicit,
                Rc::new(located),
                ProofMark::Unknown,
            );
            let mut cx = kernel::Ctx::new(g, def.span());
            let e = kernel::check(&mut cx, &located, def.ty_value()).unwrap_err();
            assert_eq!(e.code, "E-RESOURCE");
            assert!(e.message.contains("type checker"), "{}", e.message);
        }
        {
            let _op = g.machine.budget.operation(Limits::default());
            assert_eq!(
                pretty::term_in_full(g, &[], body),
                Err(ResourceError::Nesting("printer"))
            );
        }
        {
            // For an error message, the part it can't reach is `…`.
            let _op = g.machine.budget.operation(Limits::default());
            assert!(pretty::term(g, &[], body).contains('…'));
        }
        {
            let _op = g.machine.budget.operation(Limits::default());
            let span = g.def(id).span();
            let e = stitchwort_core::termination::check(g, body, id, "g", span).unwrap_err();
            assert_eq!(e.code, "E-RESOURCE");
            assert!(e.message.contains("termination"), "{}", e.message);
        }
        {
            // Hashing walks a term with a work list, so any depth hashes.
            let _op = g.machine.budget.operation(Limits::default());
            assert!(def_hash(g, id).unwrap().is_some());
        }
        {
            // The same depth in a lemma's type: hashing and the printer walk
            // it, and the closing search counts what its conclusion names
            // (SW-3190).
            let (mut session, id) = with_deep_type(1_000_000);
            {
                let g = &session.elab.ev();
                let _op = g.machine.budget.operation(Limits::default());
                assert!(def_hash(g, id).unwrap().is_some());
            }
            {
                let g = &session.elab.ev();
                let _op = g.machine.budget.operation(Limits::default());
                assert_eq!(
                    pretty::term_in_full(g, &[], g.def(id).ty()),
                    Err(ResourceError::Nesting("printer"))
                );
                assert!(pretty::term(g, &[], g.def(id).ty()).contains('…'));
            }
            // The session's default stack budget is more than a test
            // thread has.
            session.elab.options.limits.stack = 1 << 20;
            let candidates = {
                let _op = session
                    .elab
                    .ev()
                    .machine
                    .budget
                    .operation(Limits::default());
                session
                    .elab
                    .search_candidates(&|item, _| item == Item::Def(id))
            };
            assert_eq!(candidates.len(), 1);
            // A goal that is an instance of the deep conclusion (`n := 0`).
            // Matching it walks both terms with the unifier, which stops
            // at its depth limit, so the candidate runs out of budget
            // and no hit reaches `defs_named` or `named`; those two are
            // covered by `closing`'s own test.
            let (f, nat) = {
                let g = &session.elab.kernel;
                let f = (g.env.defs().iter())
                    .position(|d| &**d.name() == "f")
                    .unwrap();
                let Term::Pi(_, _, nat, _, _) = g.env.defs()[id.0].ty().strip_loc() else {
                    panic!("a function type")
                };
                (DefId(f), nat.clone())
            };
            let zero = || Rc::new(Term::Nat(Rc::new(0u32.into())));
            let deep = deep_term(Term::Def(f), (*zero()).clone(), 1_000_000);
            let target = Term::Eq(Some(nat), Rc::new(deep), zero());
            let snapshot = stitchwort_elab::GoalSnapshot::target_for_tests(target);
            let span = session.elab.ev().def(id).span();
            let goal = session.elab.open_goal_at(&snapshot, span);
            let _op = session
                .elab
                .ev()
                .machine
                .budget
                .operation(Limits::default());
            let goal = goal.expect("a deep goal opens");
            let plans = session.elab.closing_plans(&goal, &candidates, &|_| true, 5);
            assert!(plans.plans.is_empty());
            assert_eq!(plans.found.stats.out_of_budget_items, [Item::Def(id)]);
        }
        let e = session.extract().err().expect("too deep to generate");
        assert_eq!(e.code, "E-RESOURCE");
        assert!(e.message.contains("JavaScript"), "{}", e.message);
        assert_eq!(e.labels.len(), 1, "points at the definition");
    });
}

/// Hashing a definition hashes what it refers to first, however long the
/// chain (SW-6822).
#[test]
fn long_chains_of_definitions_to_hash() {
    isolated("long_chains_of_definitions_to_hash", || {
        let (mut session, _) = with_deep_definition(1);
        let g = &mut session.elab.kernel;
        let first = g.env.defs().len() - 1;
        for i in 0..100_000 {
            let body = Some(Rc::new(Term::Def(DefId(g.env.defs().len() - 1))));
            g.env
                .push_copy_unchecked_for_tests(DefId(first), format!("chain{i}").into(), body);
        }
        let g = &session.elab.ev();
        let _op = g.machine.budget.operation(Limits::default());
        let hash = def_hash(g, DefId(g.env.defs().len() - 1));
        assert!(matches!(hash, Ok(Some(_))), "{hash:?}");
    });
}

/// An expression typed in, too deep to parse or to print.
#[test]
fn deep_expressions_to_evaluate() {
    isolated("deep_expressions_to_evaluate", || {
        let mut session = Session::new();
        let text = nested(1_000_000, "Succ (", "0");
        let error = session.parse_expression("<input>", &text).unwrap_err();
        assert_eq!(error.code, "E-RESOURCE");
        // `S (S (… Z))` for a data type without a compact form parses (the
        // nesting is built by evaluation) but is too deep to print in full.
        session
            .load(
                "unary.sw",
                "type Unary : Type =\n  \
                 | Z\n  \
                 | S (u : Unary)\n\n\
                 def deep : Nat -> Unary\n  \
                 | Zero => Z\n  \
                 | Succ n => S (deep n)\n",
            )
            .expect("checks");
        let expr = session.parse_expression("<input>", "deep 100000").unwrap();
        let error = session.elab.eval_expr(&expr).unwrap_err();
        assert_eq!(error.code, "E-RESOURCE");
        assert!(error.message.contains("printer"), "{}", error.message);
    });
}

/// `n` layers of `new` over `base`, each `with literals`, and a definition
/// at the outermost, whose literal `lit` is wrapped once per layer.
fn new_layers(x: &str, n: usize, base: &str, lit: &str) -> String {
    let mut text = format!("import Std (Float)\n\ntype {x}L0 = new {base} with literals\n");
    for i in 1..=n {
        text.push_str(&format!("type {x}L{i} = new {x}L{} with literals\n", i - 1));
    }
    text.push_str(&format!("def {x} : {x}L{n} := {lit}\n"));
    text
}

/// A literal at a `new` type nested over a `new` type, and so on, recurses
/// once per layer: a deep nest checks or is an `E-RESOURCE`, never a crash
/// (SW-5355).
#[test]
fn nested_new_types_take_a_decimal_literal() {
    isolated("nested_new_types_take_a_decimal_literal", || {
        let mut session = Session::new();
        for (i, n) in [3, 300].into_iter().enumerate() {
            let code = first_error(
                &mut session,
                &format!("d{i}.sw"),
                &new_layers(&format!("D{i}"), n, "Float", "1.5"),
            );
            println!("layers {n}: {code:?}");
            assert!(matches!(code, None | Some("E-RESOURCE")), "{n}: {code:?}");
            if n == 3 {
                assert_eq!(code, None);
            }
        }
    });
}

/// [`nested_new_types_take_a_decimal_literal`] for a numeral.
#[test]
fn nested_new_types_take_a_numeral() {
    isolated("nested_new_types_take_a_numeral", || {
        let mut session = Session::new();
        for (i, n) in [3, 300].into_iter().enumerate() {
            let code = first_error(
                &mut session,
                &format!("n{i}.sw"),
                &new_layers(&format!("N{i}"), n, "Nat", "7"),
            );
            println!("layers {n}: {code:?}");
            assert!(matches!(code, None | Some("E-RESOURCE")), "{n}: {code:?}");
            if n == 3 {
                assert_eq!(code, None);
            }
        }
    });
}

/// `def x (a0: Nat): Nat := match a0 with | Zero => 0 | Succ a1 => (match
/// a1 with …)`, `n` matches deep, each in the last arm of the one around
/// it: every level stands on the case tree's frames (`check_tree` and the
/// split it checks), the expression checker's (`check`, `check_value`) and
/// the kernel's.
fn nested_matches_program(n: usize) -> String {
    let mut body = "0".to_string();
    for i in (0..n).rev() {
        body = format!(
            "(match a{i} with | Zero => {i} | Succ a{} => {body})",
            i + 1
        );
    }
    format!("def x (a0: Nat): Nat := {body}\n")
}

/// Whether `n` nested matches check with a stack guard of `bytes`.
fn matches_check_within(n: usize, bytes: usize) -> bool {
    let mut session = Session::new();
    session.elab.options.limits = Limits {
        stack: bytes,
        ..Limits::default()
    };
    match first_error(&mut session, "x.sw", &nested_matches_program(n)) {
        None => true,
        Some("E-RESOURCE") => false,
        Some(code) => panic!("{n} nested matches: {code}"),
    }
}

/// Nested matches under WebKit's guard of 192 KiB (SW-6776): each level
/// took the case tree's frame of 1.9 KiB in the playground's WebAssembly,
/// with `check_value`'s 1 KiB and `check`'s 0.6 KiB, and `Aoc.Common` ran
/// out there. With their rarer forms out of line, 29 levels check natively
/// under the guard, where 19 did before; 25 is between.
#[test]
fn nested_matches_under_webkits_guard() {
    isolated("nested_matches_under_webkits_guard", || {
        assert!(
            matches_check_within(25, guard(192)),
            "25 nested matches no longer check under WebKit's guard (SW-6776: 29 did, 19 \
             before): a recent change made the frames of `check_tree`, `check_value` or \
             `check` bigger; `task stack:wasm -- --peak-only Aoc.Common` shows them"
        );
    });
}

/// `match step a0 with | None => 0 | Some a1 => (match step a1 with …)`, `n`
/// matches deep: each on a call, so generalised, where
/// [`nested_matches_program`]'s are on variables.
fn nested_matches_on_calls_program(n: usize) -> String {
    let mut body = "0".to_string();
    for i in (0..n).rev() {
        body = format!(
            "(match step a{i} with | None => {i} | Some a{} => {body})",
            i + 1
        );
    }
    format!(
        "import Std (Nat, Option)\n\n\
         def step (n: Nat): Option Nat := if n == 0 then None else Some (n - 1)\n\n\
         def chain (a0: Nat): Nat := {body}\n"
    )
}

/// Nested matches on calls under WebKit's guard of 192 KiB (SW-9226): 20
/// need 184 KiB natively, and 361 with what reads a scrutinee and what
/// checks a failed `match` another way in the frames that the arms' matches
/// stand on. In the playground, whose frames are smaller, 40 check.
#[test]
fn nested_matches_on_calls_under_webkits_guard() {
    isolated("nested_matches_on_calls_under_webkits_guard", || {
        let mut session = Session::new();
        session.elab.options.limits = Limits {
            stack: guard(192),
            ..Limits::default()
        };
        let error = first_error(&mut session, "x.sw", &nested_matches_on_calls_program(16));
        assert_eq!(
            error, None,
            "16 nested matches on calls no longer check under WebKit's guard: `task stack:wasm` \
             shows the frames they stand on"
        );
    });
}

/// `(match | None => 0 | Some a1 => …) (step a0)`, `n` clause lambdas deep,
/// each called in place in the last arm of the one before; or, `piped`, each
/// `step a0 |> match | …`.
fn nested_clause_lambdas_program(n: usize, piped: bool) -> String {
    let mut body = "0".to_string();
    for i in (0..n).rev() {
        let lambda = format!("(match | None => {i} | Some a{} => {body})", i + 1);
        body = match piped {
            true => format!("step a{i} |> {lambda}"),
            false => format!("{lambda} (step a{i})"),
        };
    }
    format!(
        "import Std (Nat, Option)\n\n\
         def step (n: Nat): Option Nat := if n == 0 then None else Some (n - 1)\n\n\
         def chain (a0: Nat): Nat := {body}\n"
    )
}

/// The code `text` is refused with under WebKit's guard of 192 KiB, if it is.
fn error_under_webkits_guard(text: &str) -> Option<&'static str> {
    let mut session = Session::new();
    session.elab.options.limits = Limits {
        stack: guard(192),
        ..Limits::default()
    };
    first_error(&mut session, "x.sw", text)
}

/// Nested clause lambdas under WebKit's guard of 192 KiB (SW-9233): with the
/// snapshots, and what comes before and after a lambda's body, in the frames
/// that the body stands on, 14 needed 323 KiB natively. In the playground,
/// whose frames are smaller, 40 check. `task stack:wasm` shows the frames.
#[test]
fn nested_clause_lambdas_under_webkits_guard() {
    isolated("nested_clause_lambdas_under_webkits_guard", || {
        let program = nested_clause_lambdas_program(14, false);
        assert_eq!(error_under_webkits_guard(&program), None);
    });
}

/// The same, with what each lambda takes piped into it: 16 needed 292 KiB.
#[test]
fn nested_piped_clause_lambdas_under_webkits_guard() {
    isolated("nested_piped_clause_lambdas_under_webkits_guard", || {
        let program = nested_clause_lambdas_program(16, true);
        assert_eq!(error_under_webkits_guard(&program), None);
    });
}

/// `((step a0).map (match | 0 => 0 | Succ a1 => …)).getOr 0`, `n` clause
/// lambdas deep, each a callback of the call that the one before it gives.
fn nested_callbacks_program(n: usize) -> String {
    let mut body = "0".to_string();
    for i in (0..n).rev() {
        let after = i + 1;
        body = format!("((step a{i}).map (match | 0 => {i} | Succ a{after} => {body})).getOr 0");
    }
    format!(
        "import Std (Nat, Option)\n\n\
         def step (n: Nat): Option Nat := if n == 0 then None else Some (n - 1)\n\n\
         def chain (a0: Nat): Nat := {body}\n"
    )
}

/// Nested callbacks of calls under WebKit's guard of 192 KiB (SW-9235): 8
/// needed 307 KiB, and need 175. Each level stands on the frames that find the
/// callee of a call, run its receiver, and check the callback's `match` as a
/// computation, so 7 is where the test keeps a tenth of the guard spare.
#[test]
fn nested_callbacks_of_calls_under_webkits_guard() {
    isolated("nested_callbacks_of_calls_under_webkits_guard", || {
        let program = nested_callbacks_program(7);
        assert_eq!(error_under_webkits_guard(&program), None);
    });
}

/// Nested lambdas and the function type they are checked against, under
/// WebKit's guard of 192 KiB (SW-9233): 80 needed 266 KiB. It is the type
/// that takes the most.
#[test]
fn nested_function_types_under_webkits_guard() {
    isolated("nested_function_types_under_webkits_guard", || {
        let n = 80;
        let program = format!(
            "def x : {}Nat := {}0\n",
            "Nat -> ".repeat(n),
            "y => ".repeat(n)
        );
        assert_eq!(error_under_webkits_guard(&program), None);
    });
}

/// `cases` on a right-nested disjunction `m < j ∨ (m < j ∨ …)`, `n` deep,
/// its leaves closed by `arithmetic` on `n < k ∨ n ≥ k`: the proof is `n`
/// nested `match`es, each standing on `cases::node` and the split's
/// frames, and each leaf's arithmetic proof splits the goal's `Bool`.
fn nested_cases_program(n: usize) -> String {
    let mut h = "m < j".to_string();
    for _ in 1..n {
        h = format!("{h} ∨ m < j");
    }
    format!("theorem t ∀ (n k m j: Nat) (h: {h}): n < k ∨ n ≥ k := cases h then arithmetic\n")
}

/// Nested `cases` 20 deep, as in
/// `nested_cases_of_arithmetic_disjunctions_under_webkits_guard` below,
/// under WebKit's guard. Each level of the splits stands on 18 frames, from
/// `check` through the `match` the split makes to `cases::node` again:
/// 14.4 KiB a level natively until SW-6809 moved the work before and after
/// each recursive call out of line, which brought it to about 6.4 and the
/// deepest nesting under the guard from about 11 levels to 22. If this fails, a
/// change made one of those frames bigger: `task stack:peak` on a file of
/// `nested_cases_program(40)` shows them.
#[test]
fn nested_cases_twenty_deep_under_webkits_guard() {
    isolated("nested_cases_twenty_deep_under_webkits_guard", || {
        let mut session = Session::new();
        session.elab.options.limits = Limits {
            stack: guard(192),
            ..Limits::default()
        };
        assert_eq!(
            first_error(&mut session, "x.sw", &nested_cases_program(20)),
            None
        );
    });
}

/// Nested `cases` 40 deep, each level splitting a disjunction and each leaf
/// closed by `arithmetic`, under WebKit's guard (SW-6786). AoC 2018 day 6's
/// proofs stood on 24 such `cases` levels and 18 arithmetic splits. Each
/// level took 6.9 KiB natively until SW-6814 sent a split's alternatives
/// straight on to the next case, not through `check`, and its `match`
/// through one frame, not five: about 3.6 KiB a level since. If this fails,
/// `task stack:peak` on a file of `nested_cases_program(40)` shows which
/// frames grew.
#[test]
fn nested_cases_of_arithmetic_disjunctions_under_webkits_guard() {
    isolated(
        "nested_cases_of_arithmetic_disjunctions_under_webkits_guard",
        || {
            let mut session = Session::new();
            session.elab.options.limits = Limits {
                stack: guard(192),
                ..Limits::default()
            };
            assert_eq!(
                first_error(&mut session, "x.sw", &nested_cases_program(40)),
                None
            );
        },
    );
}

/// The 40-level program under a guard 2 KiB below WebKit's, so that a build
/// whose frames come out a little larger doesn't fail the test above (SW-6825:
/// main's build sat under 1 KiB from it, and failed). The deepest point of
/// the splits' leaves was a 40-deep disjunction type read by `lift::Replace`,
/// which stood 656 bytes of frames on each level of it; it now walks such a
/// chain in a loop.
#[test]
fn nested_cases_of_arithmetic_disjunctions_keep_a_margin_under_webkits_guard() {
    isolated(
        "nested_cases_of_arithmetic_disjunctions_keep_a_margin_under_webkits_guard",
        || {
            let mut session = Session::new();
            session.elab.options.limits = Limits {
                stack: guard(190),
                ..Limits::default()
            };
            assert_eq!(
                first_error(&mut session, "x.sw", &nested_cases_program(40)),
                None
            );
        },
    );
}

/// The 40-level program with 16 KiB to spare under WebKit's guard. Builds
/// differ in their frames: the main checkout's release build is incremental,
/// 256 codegen units with no inlining across them, where a lane's goes
/// through kache, which drops the incremental flag; at SW-6825 the first
/// needed a guard of 193 KiB and the second 189 (SW-6828). With
/// [`Diagnostic`](stitchwort_syntax::Diagnostic) one pointer, so that the
/// results every level's frames hold are the size of a term, they need 134
/// and 143.
///
/// Those figures are arm64's, whose limit is 176. A lane's build needs 138
/// (SW-8575), 38 below it, and the deepest point is the last of the 40 cases,
/// at 1,680 bytes a level. Reading the statement's 40-deep `∨` takes 592 a
/// level. `STITCHWORT_NESTING_GUARD=find` measures it again. The library is
/// loaded first, under the default limits: its own proofs are checked in the
/// session too, and until then one of them, the derived `Ord Omega.Fact`, set
/// the figure (148), not this program. On x86-64 the same program
/// needs 179 (measured 25 Dec 2026 in a lane's build, SW-8492; 181 before
/// `arithmetic`'s reader and prover were split into smaller frames), so its
/// limit is 184, 8 KiB below WebKit's guard. The browser runs WebAssembly,
/// whose frames are neither's: this test only shows when they grow.
#[test]
fn nested_cases_of_arithmetic_disjunctions_keep_16_kib_under_webkits_guard() {
    isolated(
        "nested_cases_of_arithmetic_disjunctions_keep_16_kib_under_webkits_guard",
        || {
            let kib = if cfg!(target_arch = "x86_64") {
                184
            } else {
                176
            };
            let mut session = Session::new();
            // Loads the library files the deep program uses.
            let shallow = nested_cases_program(2).replace("theorem t", "theorem shallow");
            assert_eq!(first_error(&mut session, "shallow.sw", &shallow), None);
            session.elab.options.limits = Limits {
                stack: guard(kib),
                ..Limits::default()
            };
            assert_eq!(
                first_error(&mut session, "x.sw", &nested_cases_program(40)),
                None
            );
        },
    );
}

/// `algebra` reading `571 * w`, which computes to `w + 570 * w` and so on
/// down, a sum 571 deep, under WebKit's guard (SW-6789). Its reader took a
/// level of recursion for each sum's right operand (and for each `Succ` of
/// `571 + t`), 352 B a level in the browser, so AoC 2026 day 3's
/// `squareLogTotal` peaked at 241 KiB; it now walks such chains in a loop,
/// recursing only into left operands, and reads the same side.
#[test]
fn a_long_literal_product_in_algebra_reads_under_webkits_guard() {
    isolated(
        "a_long_literal_product_in_algebra_reads_under_webkits_guard",
        || {
            let mut session = Session::new();
            session.elab.options.limits = Limits {
                stack: guard(192),
                ..Limits::default()
            };
            let program = "theorem t ∀ (t w: Nat): (571 + t) * w = 571 * w + t * w := algebra\n";
            assert_eq!(first_error(&mut session, "x.sw", program), None);
        },
    );
}

/// `algebra` reflects a product with a number on its left as the product,
/// `NMul (NAdd (NNum 571) t) w` for `(571 + t) * w`, not as the sum
/// `w + (w + (… + t * w))` 571 deep that `Nat.mul` computes it to before
/// `algebra` sees it (SW-6792); `571 * (n * n)` likewise, which computes to
/// 571 copies of `n * n`. The proof terms stay as shallow as the statements.
#[test]
fn algebra_reflects_a_literal_product_as_a_product() {
    isolated("algebra_reflects_a_literal_product_as_a_product", || {
        let mut session = Session::new();
        let program = "theorem t ∀ (t w: Nat): (571 + t) * w = 571 * w + t * w := algebra\n\
            theorem u ∀ (t n: Nat): (571 + t) * (n * n) = 571 * (n * n) + t * (n * n) := algebra\n";
        assert_eq!(first_error(&mut session, "x.sw", program), None);
        let g = &session.elab.ev();
        for name in ["t", "u"] {
            let def = g
                .env
                .defs()
                .iter()
                .rev()
                .find(|d| d.name().rsplit('.').next() == Some(name))
                .expect("the theorem is defined");
            let body = def.body().expect("a body");
            let mut depth = 0;
            let mut size = 0;
            let mut pending: Vec<(&Term, usize)> = vec![(&**body, 1)];
            while let Some((term, level)) = pending.pop() {
                size += 1;
                depth = depth.max(level);
                term.for_each_child(|child, _| pending.push((child, level + 1)));
            }
            println!("{name}: depth {depth} size {size}");
            assert!(depth < 100, "`{name}`'s proof term is {depth} deep");
        }
    });
}

/// The other ends of a sum of copies that `algebra` reads (SW-6792): one
/// copy then a product stuck on its left (`NSucc t * w`), a folded `k * w`
/// or `w * k` after it, and copies followed by something else, read as a sum.
#[test]
fn algebra_reads_short_sums_of_copies() {
    let mut session = Session::new();
    let program = "theorem a ∀ (t w: Nat): w + t * w = (t + 1) * w := algebra\n\
        theorem b ∀ (w: Nat): w + 3 * w = 4 * w := algebra\n\
        theorem c ∀ (w: Nat): w + w * 3 = 4 * w := algebra\n\
        theorem d ∀ (v w: Nat): w + (w + v) = 2 * w + v := algebra\n";
    assert_eq!(first_error(&mut session, "x.sw", program), None);
}

/// Whether a call may drop an array it is given is asked at every call, and
/// answered from the whole body of what is called. For a function that calls
/// itself that is worked out once for each parameter, not at every one of its
/// calls: a `match` of some hundred cases on records took 100 s (SW-9269).
#[test]
fn a_bodys_parameters_are_followed_once_however_often_it_calls_itself() {
    let walks = |calls: usize| {
        let sum = vec!["f left r + f right r"; calls].join(" + ");
        let program = format!(
            "import Std (Array)

type Tree = | Leaf | Node (left: Tree) (right: Tree)

type Rec = {{ a: Nat, b: Nat, cells: Array Nat }}

def f (t: Tree) (r: Rec): Nat := match t, r with
  | Node left right, ({{ a = 1, b = 0, .. }} | {{ a = 2, b = 1, .. }}) => {sum}
  | _, _ => 0\n"
        );
        let mut session = Session::new();
        stitchwort_elab::work_counts::reset();
        assert_eq!(first_error(&mut session, "x.sw", &program), None);
        stitchwort_elab::work_counts::counts().handed_on_walks
    };
    let few = walks(2);
    assert!(few > 0, "nothing was followed");
    assert_eq!(walks(16), few);
}

/// The body of an arm of a `match` inside another is checked once for each
/// case of the outer one, and each check's term is held until the declaration
/// is done. What an implicit type argument in it turned out to be is written
/// into it at once, not left as an unknown applied to every variable in
/// scope: a definition of 40 lines took over 2 GB (SW-9274). The first few
/// arms' terms, before there are enough unknowns to matter, are left as they
/// are, so more cases leave hardly more.
#[test]
fn an_arms_term_does_not_keep_the_unknowns_of_its_types() {
    let few = types_left("| Node Leaf Leaf => [1]");
    let many = types_left(
        "| Node Leaf Leaf => [1]
  | Node (Node Leaf Leaf) Leaf => [5]
  | Node Leaf (Node (Node _ _) Leaf) => [6]",
    );
    println!("{few} arguments left, then {many}");
    assert!(few > 0, "nothing was counted");
    assert!(many * 4 < few * 5, "{few} arguments left, then {many}");
}

/// The arguments of solved unknowns left in the arms of a `match` whose last
/// arm is another, after the arms `first`.
fn types_left(first: &str) -> usize {
    let sum = vec!["[1, 2].toArray.toList.map (x => x + 1)"; 40].join(" ++ ");
    let program = format!(
        "import Std (Array)

type Tree = | Leaf | Node (left: Tree) (right: Tree)

type Rec = {{ a: Nat, b: Nat, cells: Array Nat }}

def f (t: Tree) (r: Rec): List Nat := match t with
  {first}
  | whole => match r, whole with
    | {{ a = 1, b = 0, .. }}, Node Leaf (Node Leaf _) => [2]
    | {{ a = 2, b = 1, .. }}, Node (Node _ Leaf) _ => [3]
    | {{ b = 3, .. }}, Leaf => [4]
    | _, _ => {sum}\n"
    );
    let mut session = Session::new();
    stitchwort_elab::work_counts::reset();
    assert_eq!(first_error(&mut session, "x.sw", &program), None);
    stitchwort_elab::work_counts::counts().arguments_left
}

/// Making the induction theorem of a definition asks how a guarded arm's
/// patterns differ from the values of a case. Two equal numbers don't, which
/// is said at once: with one constructor at a time taken off both, a large
/// one ran out of stack.
#[test]
fn a_guarded_arm_for_a_large_number_checks() {
    isolated("a_guarded_arm_for_a_large_number_checks", || {
        let mut session = Session::new();
        let program = "def f (n: Nat) (r: Bool): Nat :=
  match n with
    | 0 => 0
    | Succ m =>
      match m with
        | 9223372036854775807 if r => f m r
        | _ => 1
";
        assert_eq!(first_error(&mut session, "Main", program), None);
    });
}
