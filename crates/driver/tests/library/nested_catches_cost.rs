//! Guards the checker steps, and the size of the finished term, of calls that
//! handle an ability inside each other: `Fail.toResult (() => …)` in a block of
//! the function given to another, and so on (SW-7643).
//!
//! Each level took four to five times those of the one inside it, for two
//! reasons. Whether such a call performs is found by trying it as a plain call,
//! which checks the function given and everything inside; so did the try of the
//! call around it, and the run (`known_arms::not_plain_once`). And the row of
//! each call ended in the row of the one around it, written out three times
//! (`rows::flat_row`).

use stitchwort_driver::driver::{Session, par_map};

const STACK: usize = 64 * 1024 * 1024;

const START: &str = "import Std (Fail, Nat, Result, State, Text)

def num (r: Result Nat Text): Nat := match r with
  | Ok n => n
  | Err e => e.length

def step (i: Nat) (x: Nat): {State Nat, Fail} Nat :=
  State.modify (s => s + x)
  Fail.ensure (State.get () ≠ i) \"no\"
  i
";

/// `count` catches in the function given to another, each the value of a `let`
/// in the block of the one around it. `through`: whether the result goes
/// through a plain function in the same line.
fn catches(count: usize, through: bool) -> String {
    let caught = |body: &str| match through {
        true => format!("num (Fail.toResult (() => {body}))"),
        false => format!("Fail.toResult (() => {body})"),
    };
    let mut body = "step 0 x".to_string();
    for i in 0..count {
        let used = match through {
            true => format!("a{i}"),
            false => format!("(num a{i})"),
        };
        body = format!(
            "(let a{i} := {}; State.modify (s => s + {used}); step {} {used})",
            caught(&body),
            i + 1
        );
    }
    format!("def body (x: Nat): {{State Nat}} Nat := num (Fail.toResult (() => {body}))\n")
}

/// The steps that `text` takes after [`START`], and the nodes of the
/// definitions it makes.
fn cost(text: &str) -> (u64, usize) {
    let mut session = Session::for_stack(STACK);
    let mark = session.mark();
    // The first load also loads the library.
    load(&mut session, START);
    session.rewind(&mark);
    let start = load(&mut session, START);
    session.rewind(&mark);
    let defs = session.elab.kernel.env.defs().len();
    let steps = load(&mut session, &format!("{START}\n{text}")) - start;
    let nodes = (session.elab.kernel.env.defs()[defs..].iter())
        .filter(|def| def.name().to_string().ends_with("body"))
        .map(|def| def.body().map_or(0, |b| b.subterms().count()))
        .sum();
    (steps, nodes)
}

/// Loads `text` into `session`: the steps it took.
fn load(session: &mut Session, text: &str) -> u64 {
    let before = session.elab.kernel.machine.budget.total_work();
    if let Err(ds) = session.load("nested_catches.sw", text) {
        let text: String = ds
            .iter()
            .map(|d| format!("{}: {}\n", d.code, d.message))
            .collect();
        panic!("the program doesn't check:\n{text}");
    }
    session.elab.kernel.machine.budget.total_work() - before
}

/// From 3 catches to 6 the steps and the nodes may grow about as the cube of
/// the depth, eight times. They grew 100 and 27 times.
#[test]
fn nested_catches_do_not_multiply() {
    let cases: Vec<(bool, usize)> = [true, false]
        .into_iter()
        .flat_map(|through| [3, 6].map(|count| (through, count)))
        .collect();
    let costs = par_map(STACK, &cases, |&(through, count)| {
        cost(&catches(count, through))
    });
    let mut failures = Vec::new();
    for (case, pair) in cases.chunks(2).zip(costs.chunks(2)) {
        let [(steps, nodes), (more_steps, more_nodes)] = pair else {
            unreachable!()
        };
        let through = case[0].0;
        println!(
            "through a function {through}: 3 catches {steps} steps and {nodes} nodes, \
             6 catches {more_steps} and {more_nodes}"
        );
        assert!(*nodes > 0, "no `body` was made");
        if *more_steps > *steps * 8 {
            failures.push(format!(
                "6 catches took {more_steps} steps, 3 took {steps} (through {through})"
            ));
        }
        if *more_nodes > *nodes * 8 {
            failures.push(format!(
                "6 catches made {more_nodes} nodes, 3 made {nodes} (through {through})"
            ));
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}
