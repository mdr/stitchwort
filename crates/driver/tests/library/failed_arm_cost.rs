//! Guards the checker steps of a proof that fails under several `match`es
//! (`failed_arm_cost/handler.sw`): one about a handler, with the mistake in
//! the innermost arm. Each `match` that fails is checked again other ways,
//! and each way checked every arm again, so the mistake was found 94 times
//! over and took 50 M steps, where the proof without it takes 2 M; one two
//! `match`es deeper took 2.6 billion and twelve minutes (SW-8326,
//! `crates/elab/src/known_arms.rs`).

use stitchwort_driver::driver::Session;
use stitchwort_syntax::Severity;

const STACK: usize = 64 * 1024 * 1024;

const PROGRAM: &str = include_str!("failed_arm_cost/handler.sw");

/// The most steps the mistake may add: 14 M after SW-8326, 48 M before.
const LIMIT: u64 = 25_000_000;

/// The mistake, and what was meant.
const MISTAKE: [&str; 2] = [".whereIs .show id", ".whereIs .id id"];

/// Loads `text` into `session`: the steps it took, and the codes and
/// messages of its errors.
fn load(session: &mut Session, text: &str) -> (u64, Vec<String>) {
    let before = session.elab.kernel.machine.budget.total_work();
    let errors = match session.load("failed_arm_cost.sw", text) {
        Ok(_) => Vec::new(),
        Err(ds) => (ds.iter())
            .filter(|d| d.severity == Severity::Error)
            .map(|d| format!("{}: {}", d.code, d.message))
            .collect(),
    };
    let steps = session.elab.kernel.machine.budget.total_work() - before;
    (steps, errors)
}

#[test]
fn an_error_under_nested_matches_is_found_in_a_few_checks() {
    let right = PROGRAM.replace(MISTAKE[0], MISTAKE[1]);
    assert_ne!(right, PROGRAM, "the program has the mistake");
    let [(right, none), (wrong, errors)] = stitchwort_driver::driver::par_map(STACK, &[()], |()| {
        let mut session = Session::for_stack(STACK);
        // Each load after the mark checks the library files the program uses
        // too, so only the difference between two is bounded.
        let imports: String = (PROGRAM.lines())
            .filter(|l| l.starts_with("import"))
            .map(|l| format!("{l}\n"))
            .collect();
        assert_eq!(load(&mut session, &imports).1, Vec::<String>::new());
        let mark = session.mark();
        let right = load(&mut session, &right);
        session.rewind(&mark);
        [right, load(&mut session, PROGRAM)]
    })
    .remove(0);
    assert_eq!(none, Vec::<String>::new());
    assert_eq!(
        errors,
        ["E-TYPE-MISMATCH: `(Sql.is id).on (.show)` here, but `(Sql.is id).on (.id)` is expected"]
    );
    let added = wrong.saturating_sub(right);
    println!("without the mistake {right} steps, with it {added} more");
    assert!(
        added < LIMIT,
        "the mistake adds {added} steps to {right}, over {LIMIT} (48 M before SW-8326)"
    );
}
