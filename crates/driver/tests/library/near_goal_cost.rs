//! Guards the steps of `examples/accept/cases-near-goal-first.sw`: a `cases`
//! with many facts in scope splits what the goal waits for, and what the facts
//! about its variables do, before it has taken the others apart in every
//! combination (SW-9357, SW-8686).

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
