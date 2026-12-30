//! When a constant that takes work to compute is computed (SW-7527): the
//! steps that programs which read one never, once and twice take, on the
//! machine, natively and on the reference evaluator. Generated JavaScript
//! counts no steps: its test, of the same name, is in
//! `crates/cli/tests/extraction/extract.rs`.

use stitchwort_driver::driver::{Session, with_stack};
use stitchwort_rt::Limits;

use crate::common::{STACK, lowered, native, on_machine, ran_natively};

/// A program whose constant `table` takes work in proportion to `size`, and
/// whose `main` prints `shown`. `three` and `ignoring` are known only when it
/// runs.
fn program(size: usize, shown: &str) -> String {
    format!(
        "import Std (IO, List, Nat, Text)\n\n\
         def slow (n: Nat): Nat := match n with | Zero => 1 | Succ m => slow m + 1\n\n\
         def table: Nat := slow {size}\n\n\
         def ignore (unused n: Nat): Nat := match n with | Zero => 7 | Succ m => ignore unused m + 1\n\n\
         def pick (n: Nat): Nat → Nat := if n == 3 then (_ => 7) else (x => x)\n\n\
         def main (): {{IO}} () :=\n  \
           let three := List.length (IO.args ()) + 3\n  \
           IO.print \"${{{shown}}}\"\n"
    )
}

/// The smallest limit that `runs` is true of, which is true of any above.
fn least(runs: impl Fn(u64) -> bool) -> u64 {
    let (mut stops, mut enough) = (0, 1 << 24);
    assert!(runs(enough), "stops at {enough} steps");
    while enough - stops > 1 {
        let limit = (stops + enough) / 2;
        match runs(limit) {
            true => enough = limit,
            false => stops = limit,
        }
    }
    enough
}

/// The least steps `source` runs in, compiled: the machine and native code
/// stop alike with one less.
fn compiled_steps(source: &str) -> u64 {
    let (program, limits) = lowered(source);
    let at = |steps| Limits { steps, ..limits };
    let steps = least(|steps| on_machine(&program, at(steps)).1.is_ok());
    for limit in [steps - 1, steps] {
        let (ran, notes) = native(&program, at(limit), false);
        assert!(ran_natively(&notes), "{notes:#?}");
        assert_eq!(ran, on_machine(&program, at(limit)), "at limit {limit}");
    }
    steps
}

/// The least work `source` runs with on the reference evaluator.
fn reference_steps(source: &str) -> u64 {
    let mut session = Session::for_stack(STACK);
    session.use_test_std_cache();
    session
        .load("test.sw", source)
        .unwrap_or_else(|e| panic!("doesn't check: {e:?}"));
    let main = session.main().expect("`main` has the right type");
    let session = std::cell::RefCell::new(session);
    least(|work| {
        session.borrow_mut().elab.options.limits.work = work;
        let run = (session.borrow()).run_main(&main, &mut std::io::empty(), &mut Vec::new());
        run.is_ok()
    })
}

/// What a constant twice the size adds to the steps of a program that prints
/// `shown`: nothing if the constant isn't computed.
fn added(steps: fn(&str) -> u64, shown: &str) -> u64 {
    steps(&program(80, shown)) - steps(&program(40, shown))
}

/// A constant is computed when it is first read, and once: one that is never
/// read costs nothing, and a second read costs what a variable does. Reading
/// it is computing with it, or handing it to a function, unless the compiler
/// sees that the function has no use for it.
///
/// The reference evaluator finds the same values at another cost, which is
/// only pinned here for what docs/syntax.md says of it: it computes a constant
/// at every read, and every argument before the call.
#[test]
fn a_constant_is_computed_once_when_it_is_first_read() {
    with_stack(STACK, || {
        let costs = |shown| (added(compiled_steps, shown), added(reference_steps, shown));
        assert_eq!(costs("three"), (0, 0), "never mentioned");
        let not_reached = costs("(if three == 3 then 1 else table)");
        assert_eq!(not_reached, (0, 0), "not reached");
        let once = costs("table + three");
        assert!(once.0 > 0 && once.1 > 0, "{once:?}");
        let twice = costs("table + three + table");
        assert_eq!(twice.0, once.0, "read twice");
        assert!(twice.1 >= 2 * once.1, "{twice:?}, {once:?}");
        assert_eq!(
            costs("ignore table three"),
            (0, once.1),
            "handed to a function that has no use for it"
        );
        assert_eq!(
            costs("pick three table"),
            once,
            "handed to a function not known until the program runs"
        );
    });
}
