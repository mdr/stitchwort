//! Guards the steps of `examples/accept/cases-near-goal-first.sw`: a `cases`
//! with many facts in scope splits what the goal waits for, and what the facts
//! about its variables do, before it has taken the others apart in every
//! combination (SW-9357, SW-8686). And those of a `cases` that can't close its
//! goal, or not by splitting: it doesn't make the tries that come to nothing.

use stitchwort_driver::driver::Session;

const STACK: usize = 64 * 1024 * 1024;

/// Loads `text` into `session`: the steps it took.
fn load(session: &mut Session, name: &str, text: &str) -> u64 {
    let before = session.elab.kernel.machine.budget.total_work();
    if let Err(ds) = session.load(name, text) {
        let said: Vec<_> = ds.iter().map(|d| (&d.code, &d.message)).collect();
        panic!("{name} doesn't check: {said:?}");
    }
    session.elab.kernel.machine.budget.total_work() - before
}

/// The example is loaded twice, under other names first, so that the library
/// files it needs are checked before the steps are counted.
#[test]
fn facts_far_from_the_goal_cost_little() {
    let path = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../examples/accept/cases-near-goal-first.sw"
    );
    let program = std::fs::read_to_string(path).expect("read the example");
    let steps = stitchwort_driver::driver::par_map(STACK, &[program], |program| {
        let renamed = [
            ("Shop", "WarmShop"),
            ("Open", "WarmOpen"),
            ("note", "warmNote"),
            ("kept", "warmKept"),
            ("choose", "warmChoose"),
        ]
        .iter()
        .fold(program.clone(), |text, (from, to)| text.replace(from, to));
        let mut session = Session::for_stack(STACK);
        load(&mut session, "warm_up.sw", &renamed);
        load(&mut session, "near_goal.sw", program)
    })[0];
    println!("cases-near-goal-first.sw: {steps} steps");
    assert!(
        steps < 2_000_000,
        "the example took {steps} steps, over 2 M (1.4 M after SW-9357, 13 M before)"
    );
}

/// An example's text.
fn example(path: &str) -> String {
    let folder = concat!(env!("CARGO_MANIFEST_DIR"), "/../../examples/");
    std::fs::read_to_string(format!("{folder}{path}")).expect("read the example")
}

/// The steps that `program` takes, accepted or refused, and the code of each
/// error. It is loaded once before with its `names` changed, so that the library
/// files it needs are checked by then.
fn steps_and_errors(program: &str, names: &[&str]) -> (u64, Vec<String>) {
    let renamed = names.iter().fold(program.to_string(), |text, name| {
        let warm = match name.starts_with(char::is_uppercase) {
            true => format!("Warm{name}"),
            false => format!("warm{name}"),
        };
        text.replace(name, &warm)
    });
    let programs = [(renamed, program.to_string())];
    stitchwort_driver::driver::par_map(STACK, &programs, |(renamed, program)| {
        let mut session = Session::for_stack(STACK);
        let _ = session.load("warm_up.sw", renamed);
        let before = session.elab.kernel.machine.budget.total_work();
        let errors = match session.load("program.sw", program) {
            Ok(_) => Vec::new(),
            Err(ds) => ds.iter().map(|d| d.code.to_string()).collect(),
        };
        let steps = session.elab.kernel.machine.budget.total_work() - before;
        (steps, errors)
    })
    .remove(0)
}

/// The first case left open has values at which the goal is false, and the
/// `cases` stops there (SW-9370).
#[test]
fn a_false_goal_is_refused_at_its_first_open_case() {
    let program = example("reject/cases-goal-false-in-a-case.sw");
    let (steps, errors) = steps_and_errors(
        &program,
        &["Shift", "Person", "Duty", "own", "objections", "isAway"],
    );
    println!("cases-goal-false-in-a-case.sw: {steps} steps");
    assert_eq!(errors, ["E-CASES"]);
    assert!(
        steps < 6_000_000,
        "the refusal took {steps} steps, over 6 M (2 M after SW-9370, 133 M before)"
    );
}

/// The last try isn't made where the first has left a case open that none of
/// its equations could change (SW-9371).
#[test]
fn a_try_that_would_repeat_the_first_is_left_out() {
    let program = example("reject/cases-last-try-repeats.sw");
    let (steps, errors) = steps_and_errors(&program, &["note"]);
    println!("cases-last-try-repeats.sw: {steps} steps");
    assert_eq!(errors, ["E-CASES"]);
    assert!(
        steps < 232_000,
        "the refusal took {steps} steps, over 232,000 (218,000 after SW-9371, 247,000 before)"
    );
}

/// A law whose clause loops is closed as `byComputing` closes it, before what
/// the program does next is split again and again (SW-9374).
#[test]
fn the_law_of_a_clause_that_loops_costs_little_by_cases() {
    let program = example("accept/law-of-a-clause-by-cases.sw");
    let (steps, errors) = steps_and_errors(&program, &["Choose", "answers", "pick"]);
    println!("law-of-a-clause-by-cases.sw: {steps} steps");
    assert_eq!(errors, Vec::<String>::new());
    assert!(
        steps < 6_000_000,
        "the law took {steps} steps, over 6 M (2.4 M after SW-9374, refused after 144 M before)"
    );
}
