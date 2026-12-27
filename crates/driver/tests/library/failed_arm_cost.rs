//! Guards the checker steps of a proof that fails under several `match`es
//! (`failed_arm_cost/handler.sw`): one about a handler, with the mistake in
//! the innermost arm. Each `match` that fails is checked again other ways,
//! and each way checked every arm again, so the mistake was found 94 times
//! over and took 50 M steps, where the proof without it takes 2 M; one two
//! `match`es deeper took 2.6 billion and twelve minutes (SW-8326,
//! `crates/elab/src/known_arms.rs`).
//!
//! The same for a wrong proof of one of a service's routes
//! (`examples/reject/http-wrong-route-proof.sw`, SW-8749).

use stitchwort_driver::driver::Session;
use stitchwort_syntax::Severity;

const STACK: usize = 64 * 1024 * 1024;

const PROGRAM: &str = include_str!("failed_arm_cost/handler.sw");

/// The most steps the mistake may add: 17 M after SW-8766, 62 M before it, and
/// 48 M before SW-8326.
const LIMIT: u64 = 25_000_000;

/// The mistake, and what was meant.
const MISTAKE: [&str; 2] = [".whereIs .show id", ".whereIs .id id"];

/// A rule about every request, with the first route's proof given for the
/// second.
const ROUTES: &str = include_str!("../../../../examples/reject/http-wrong-route-proof.sw");

/// That mistake, and what was meant.
const ROUTES_MISTAKE: [&str; 2] = [
    "Route.handles (count => asks count), ())",
    "Route.handles (count => before), ())",
];

/// The most steps that mistake may add: 0.5 M after SW-8749, 7.9 M before.
const ROUTES_LIMIT: u64 = 2_000_000;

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

/// The steps of `program` with `mistake` put right, and those it takes more as
/// it is, with its errors.
fn cost(program: &str, mistake: [&str; 2]) -> (u64, u64, Vec<String>) {
    let right = program.replace(mistake[0], mistake[1]);
    assert_ne!(right, program, "the program has the mistake");
    let [(right, none), (wrong, errors)] = stitchwort_driver::driver::par_map(STACK, &[()], |()| {
        let mut session = Session::for_stack(STACK);
        // Each load after the mark checks the library files the program uses
        // too, so only the difference between two is bounded.
        let imports: String = (program.lines())
            .filter(|l| l.starts_with("import"))
            .map(|l| format!("{l}\n"))
            .collect();
        assert_eq!(load(&mut session, &imports).1, Vec::<String>::new());
        let mark = session.mark();
        let right = load(&mut session, &right);
        session.rewind(&mark);
        [right, load(&mut session, program)]
    })
    .remove(0);
    assert_eq!(none, Vec::<String>::new());
    let added = wrong.saturating_sub(right);
    println!("without the mistake {right} steps, with it {added} more");
    (right, added, errors)
}

#[test]
fn an_error_under_nested_matches_is_found_in_a_few_checks() {
    let (right, added, errors) = cost(PROGRAM, MISTAKE);
    assert_eq!(
        errors,
        ["E-TYPE-MISMATCH: `(Sql.is id).on (.show)` here, but `(Sql.is id).on (.id)` is expected"]
    );
    assert!(
        added < LIMIT,
        "the mistake adds {added} steps to {right}, over {LIMIT} (48 M before SW-8326)"
    );
}

#[test]
fn a_wrong_proof_of_one_route_costs_about_what_the_right_one_does() {
    let (right, added, errors) = cost(ROUTES, ROUTES_MISTAKE);
    assert_eq!(errors, ["E-TYPE-MISMATCH: type mismatch"]);
    assert!(
        added < ROUTES_LIMIT,
        "the mistake adds {added} steps to {right}, over {ROUTES_LIMIT} (7.9 M before SW-8749)"
    );
}

/// A rule about every request to a service, with its routes found (`_`).
const RULE: &str = include_str!("../../../../examples/accept/http-endpoint-rule.sw");

const FOUND: &str = "Http.Routes.everyHandler _ request";

/// The same with the routes written out, as the service has them.
const WRITTEN: &str = "Http.Routes.everyHandler
    [
      Route.serving Desk.place placed,
      Route.serving Desk.look (id => looked carrier id),
      Route.serving Desk.note ((parcel, new) => noted parcel new)
    ]
    request";

/// The most steps that writing them may add: 638 M before SW-8766, when a
/// body that failed with its rows unknown was checked five times more before
/// it was checked with them known.
const WRITTEN_LIMIT: u64 = 200_000_000;

#[test]
fn routes_written_out_are_not_compared_again_with_their_rows_unknown() {
    let written = RULE.replace(FOUND, WRITTEN);
    let (found, added, errors) = cost(&written, [WRITTEN, FOUND]);
    assert_eq!(errors, Vec::<String>::new());
    assert!(
        added < WRITTEN_LIMIT,
        "the routes written out add {added} steps to {found}, over {WRITTEN_LIMIT}"
    );
}
