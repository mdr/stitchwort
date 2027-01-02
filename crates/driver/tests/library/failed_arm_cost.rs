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
//!
//! And for a program whose `if` was changed after it was proved, so that a
//! `match` of the proof is on a test the goal no longer has
//! (`failed_arm_cost/stale.sw`, SW-8809).
//!
//! And for a `cases` that can't go on
//! (`examples/reject/cases-stuck-in-helper.sw`, SW-7901).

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

const STALE: &str = include_str!("failed_arm_cost/stale.sw");

/// The test as it was changed, and as the proof has it.
const STALE_TEST: [&str; 2] = ["pieces > row.pieces + 1", "pieces > row.pieces"];

/// The most steps that change may add: 14 M after SW-8809, 45 M before, when
/// the declaration was checked a second time though nothing in it asked for it.
const STALE_LIMIT: u64 = 25_000_000;

/// The same with a named test of `most` after the wrong one.
const NAMED: &str = include_str!("failed_arm_cost/named.sw");

/// The most steps that change may add there: 23 M after SW-8883, 49 M before,
/// when the declaration was checked a second time with `pieces ≥ most` restated,
/// though the arms fail for the test before it.
const NAMED_LIMIT: u64 = 35_000_000;

/// The same with one named test before the wrong one and four after it.
const LATER: &str = include_str!("failed_arm_cost/later.sw");

/// The most steps that change may add there: 24 M, and 33 M where an arm that
/// failed with the partial unfold on, and kept nothing of it, is checked again
/// with it off (`known_arms.rs`, `same_searches`; SW-8925).
const LATER_LIMIT: u64 = 28_000_000;

/// A rule with a wrong arm that is checked in seven cases.
const OTHERS: &str = include_str!("failed_arm_cost/others.sw");

/// That mistake, and what was meant.
const OTHERS_MISTAKE: [&str; 2] = ["| Err _ => some", "| Err _ => before"];

/// The most steps that mistake may add: 14 M after SW-8910, 37 M before, when
/// each failure of the arm wrote out the whole goal's types to say in which
/// case it was.
const OTHERS_LIMIT: u64 = 22_000_000;

/// A rule with the same change, and three rows more read after the test.
const BELOW_TEST: &str = include_str!("failed_arm_cost/below_test.sw");

/// The most steps that change may add there: 13 M after SW-9470, 22 M before.
const BELOW_TEST_LIMIT: u64 = 17_000_000;

/// A mistake in the first arm of that rule, above all its `match`es, and what
/// was meant.
const FIRST_ARM_MISTAKE: [&str; 2] = [
    "| None => some\n      | Some row",
    "| None => before\n      | Some row",
];

/// The most steps that mistake may add: 2.4 M after SW-9470, 19 M before.
const FIRST_ARM_LIMIT: u64 = 6_000_000;

/// The same mistake in the last of the arms that fail, below all the `match`es.
const LAST_ARM_MISTAKE: [&str; 2] = ["| Err _ => some", "| Err _ => before"];

/// The first arm with a call in it that is given a type argument from its goal.
const GIVEN_A_TYPE: &str = "| None =>
        let same: Same Nat id := sameAs id id
        before
      | Some row";

/// The most steps that mistake may add then: 7.8 M after SW-9470, 16 M before.
const LAST_ARM_LIMIT: u64 = 10_000_000;

/// A `cases` stuck on a call that throws.
const STUCK: &str = include_str!("../../../../examples/reject/cases-stuck-in-helper.sw");

/// The most steps it may take: 58 M before SW-7901, when what the program does
/// after an answer that there can't be was split over and over.
const STUCK_LIMIT: u64 = 20_000_000;

/// A session with the whole library loaded: only the steps of the programs
/// here are bounded, so no load may have a library file's in it, whose number
/// depends on whether the tests' cache had the file.
fn session() -> Session {
    let mut session = Session::eager_for_stack(STACK);
    session.use_test_library();
    session
}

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
        let mut session = session();
        let imports: String = (program.lines())
            .filter(|l| l.starts_with("import"))
            .map(|l| format!("{l}\n"))
            .collect();
        assert_eq!(load(&mut session, &imports).1, Vec::<String>::new());
        let mark = session.mark();
        // Once unmeasured: the first use of what the library declares takes
        // some thousand steps more where the cache had just been filled.
        load(&mut session, &right);
        session.rewind(&mark);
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

#[test]
fn a_match_on_a_test_since_changed_is_refused_in_one_check() {
    let (right, added, errors) = cost(STALE, STALE_TEST);
    assert_eq!(errors, ["E-TYPE-MISMATCH: type mismatch"]);
    assert!(
        added < STALE_LIMIT,
        "the change adds {added} steps to {right}, over {STALE_LIMIT} (45 M before SW-8809)"
    );
}

#[test]
fn a_named_test_after_the_wrong_one_is_no_reason_to_check_again() {
    let (right, added, errors) = cost(NAMED, STALE_TEST);
    assert_eq!(errors, ["E-TYPE-MISMATCH: type mismatch"]);
    assert!(
        added < NAMED_LIMIT,
        "the change adds {added} steps to {right}, over {NAMED_LIMIT} (49 M before SW-8883)"
    );
}

#[test]
fn an_arm_that_kept_no_partial_unfold_is_not_checked_again_without_it() {
    let (right, added, errors) = cost(LATER, STALE_TEST);
    assert_eq!(errors, ["E-TYPE-MISMATCH: type mismatch"]);
    assert!(
        added < LATER_LIMIT,
        "the change adds {added} steps to {right}, over {LATER_LIMIT} (33 M without the rule)"
    );
}

#[test]
fn naming_the_case_of_a_wrong_arm_costs_little() {
    let (right, added, errors) = cost(OTHERS, OTHERS_MISTAKE);
    assert_eq!(errors, ["E-TYPE-MISMATCH: type mismatch"]);
    assert!(
        added < OTHERS_LIMIT,
        "the mistake adds {added} steps to {right}, over {OTHERS_LIMIT} (37 M before SW-8910)"
    );
}

/// Every arm below the changed test fails, and each `match` there is checked in
/// two ways or more that are undone. Each of those went through all of its
/// arms, and so through every `match` below it (SW-9470).
#[test]
fn a_changed_test_above_other_matches_costs_no_factor_for_each() {
    let (right, added, errors) = cost(BELOW_TEST, STALE_TEST);
    assert_eq!(errors, ["E-TYPE-MISMATCH: type mismatch"]);
    assert!(
        added < BELOW_TEST_LIMIT,
        "the change adds {added} steps to {right}, over {BELOW_TEST_LIMIT}"
    );
}

/// The right arms beside a wrong one were checked in each of the ways in which
/// the `match` around them failed (SW-9470).
#[test]
fn right_arms_beside_a_wrong_one_are_not_checked_in_a_way_that_is_undone() {
    let [mistake, meant] = FIRST_ARM_MISTAKE;
    let program = BELOW_TEST.replace(STALE_TEST[0], STALE_TEST[1]);
    let (right, added, errors) = cost(&program.replace(meant, mistake), FIRST_ARM_MISTAKE);
    assert_eq!(errors, ["E-TYPE-MISMATCH: type mismatch"]);
    assert!(
        added < FIRST_ARM_LIMIT,
        "the mistake adds {added} steps to {right}, over {FIRST_ARM_LIMIT}"
    );
}

/// A wrong arm that asked nothing of type arguments fails without them too,
/// whatever a right one asked: the body isn't checked once more without them
/// (SW-9470).
#[test]
fn a_type_argument_in_a_right_arm_is_no_reason_to_check_a_wrong_one_again() {
    let [mistake, meant] = LAST_ARM_MISTAKE;
    let program = (BELOW_TEST.replace(STALE_TEST[0], STALE_TEST[1]))
        .replace(FIRST_ARM_MISTAKE[1], GIVEN_A_TYPE)
        .replace(meant, mistake);
    assert!(program.contains(GIVEN_A_TYPE), "the first arm has changed");
    let (right, added, errors) = cost(&program, LAST_ARM_MISTAKE);
    assert_eq!(errors, ["E-TYPE-MISMATCH: type mismatch"]);
    assert!(
        added < LAST_ARM_LIMIT,
        "the mistake adds {added} steps to {right}, over {LAST_ARM_LIMIT}"
    );
}

#[test]
fn a_stuck_cases_does_not_follow_a_program_that_cannot_go_on() {
    let (steps, errors) = stitchwort_driver::driver::par_map(STACK, &[()], |()| {
        let mut session = session();
        load(&mut session, STUCK)
    })
    .remove(0);
    assert_eq!(errors.len(), 1, "{errors:?}");
    assert!(errors[0].starts_with("E-CASES: "), "{errors:?}");
    assert!(
        steps < STUCK_LIMIT,
        "{steps} steps, over {STUCK_LIMIT} (58 M before SW-7901)"
    );
}

/// Two rules that aren't in a goal which computes to 80,000 nodes, in the arms
/// of a named `match`, which is checked again when one fails.
const ABSENT: &str = "\
def doubled: (n: Nat) → List Nat → List Nat
  | Zero, xs => xs
  | Succ n, xs => doubled n (xs ++ xs)

theorem absent ∀ (xs ys zs: List Nat) (n: Nat) (q: Nat → Bool) (same: zs = ys):
    doubled 14 [n, ..xs] ≠ [] :=
  match full: q n with
    | False => rewrite same then byComputing
    | True => rewrite same then byComputing
";

/// The most steps it may take: 12 M after SW-9306, 16 M before, when the rule
/// was looked for in the whole goal in each check.
const ABSENT_LIMIT: u64 = 14_000_000;

#[test]
fn a_rule_that_found_nothing_is_not_looked_for_again_in_the_same_goal() {
    let (steps, errors) = stitchwort_driver::driver::par_map(STACK, &[()], |()| {
        let mut session = session();
        load(&mut session, ABSENT)
    })
    .remove(0);
    println!("{steps} steps");
    assert_eq!(
        errors,
        ["E-REWRITE-NOTHING: `rewrite` found no `zs` in the goal"; 2]
    );
    assert!(
        steps < ABSENT_LIMIT,
        "{steps} steps, over {ABSENT_LIMIT} (16 M before SW-9306)"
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

/// The most steps more that a mistake under nine levels of functions may take
/// than one under three: 97,000 after SW-8761, 5.9 M before.
const NESTED_LIMIT: u64 = 500_000;

/// `levels` local functions, each defined in the one before, with the sum
/// `sum` in the innermost.
fn nested(levels: usize, sum: &str) -> String {
    let mut text = "import Std (Emit, State)\n\n\
                    def nested: {State Nat, Emit Text} Nat :=\n"
        .to_string();
    for level in 0..levels {
        let at = "  ".repeat(level + 1);
        text.push_str(&format!(
            "{at}let level{level} := () =>\n{at}  State.put 1\n{at}  Emit.emit \"line\"\n"
        ));
    }
    text.push_str(&format!("{}{sum}\n", "  ".repeat(levels + 1)));
    for level in (0..levels).rev() {
        text.push_str(&format!("{}level{level} ()\n", "  ".repeat(level + 1)));
    }
    text
}

/// Each level checked the mistake twice, against its result's type kept from
/// depending on the `()` and then as it was, though neither had said anything
/// of that type (SW-8761).
#[test]
fn a_mistake_in_nested_local_functions_is_not_found_twice_at_each_level() {
    let taken = stitchwort_driver::driver::par_map(STACK, &[()], |()| {
        let mut session = session();
        assert_eq!(
            load(&mut session, "import Std (Emit, State)\n").1,
            Vec::<String>::new()
        );
        let mark = session.mark();
        [3, 6, 9].map(|levels| {
            let (right, none) = load(&mut session, &nested(levels, "1 + 1"));
            assert_eq!(none, Vec::<String>::new());
            session.rewind(&mark);
            let (wrong, errors) = load(&mut session, &nested(levels, "1 + \"text\""));
            assert_eq!(
                errors,
                ["E-TYPE-MISMATCH: `+` works on `Nat`, `Int`, `Float` and `Rat`"]
            );
            session.rewind(&mark);
            println!("{levels} levels: {right} steps, {wrong} with the mistake");
            wrong
        })
    })
    .remove(0);
    // Each has the outer levels' own steps in it too, so only what a deeper
    // mistake adds is bounded.
    let more = taken[2].saturating_sub(taken[0]);
    assert!(
        more < NESTED_LIMIT,
        "at 3, 6 and 9 levels it is refused in {taken:?} steps: {more} more, over {NESTED_LIMIT}"
    );
}

/// A proof that a parser reads a place, one step for each line of it, whose
/// last step is wrong: it rewrites `wanted` by what it equals, and `wanted` is
/// in what is read too.
const CHAIN: &str = include_str!("failed_arm_cost/chain.sw");

/// That mistake, and what was meant.
const CHAIN_MISTAKE: [&str; 2] = [
    "(rewrite result.flipped then Parse.runsPure _ rest)",
    "(readAs result (Parse.runsPure _ rest))",
];

/// The most steps the mistake may add to the proof with three steps, and how
/// many more for each step before them: 29 M and 4 M after SW-9341, 71 M and
/// 96 M before.
const CHAIN_LIMITS: [u64; 2] = [40_000_000, 8_000_000];

/// [`CHAIN`] with `more` lines before it, and their steps.
fn chain(more: usize) -> String {
    let step = "(Parse.runsBind Parse.spaces _ [] (digits ++ blanks) _ rest () wanted byComputing \
                (Parse.runsSpaces [] _ byComputing (rewrite List.appendAssoc then noSpace))";
    let (program, steps) = CHAIN
        .split_once("  (Parse.runsBind Parse.nat")
        .expect("the first step");
    let mut text = program.replace("  -- BEFORE\n", &"  Parse.spaces()\n".repeat(more));
    for level in 1..=more {
        text.push_str(&format!("{}{step}\n", "  ".repeat(level)));
    }
    let steps = format!("  (Parse.runsBind Parse.nat{}", steps.trim_end());
    for line in steps.lines() {
        text.push_str(&format!("{}{line}\n", "  ".repeat(more)));
    }
    format!("{}{}\n", text.trim_end(), ")".repeat(more))
}

/// Each step has a few ways, and each way tried all the steps after it again;
/// and a type with the lines of the parser inside each other was written twice
/// for each to find that it can't be (SW-9341).
#[test]
fn a_wrong_last_step_costs_no_factor_for_each_step_before_it() {
    let added = [0, 3].map(|more| {
        let (_, added, errors) = cost(&chain(more), CHAIN_MISTAKE);
        assert_eq!(errors.len(), 1, "{errors:?}");
        assert!(errors[0].starts_with("E-TYPE-MISMATCH: "), "{errors:?}");
        added
    });
    let [first, step] = CHAIN_LIMITS;
    assert!(
        added[0] < first && added[1] < first + 3 * step,
        "with 3 and 6 steps the mistake adds {added:?} steps, over {first} and {step} for each \
         step more"
    );
}

/// A proof by `match`es on what a function asks, whose last step is wrong.
const BELOW_IFS: &str = include_str!("failed_arm_cost/below_ifs.sw");

/// That mistake, and what was meant.
const BELOW_IFS_MISTAKE: [&str; 2] = ["quiet.right.left", "quiet.right"];

/// The most steps the mistake may add below one `if`, and how many more for each
/// `if` above that: 2.2 M and 0.3 M after SW-9449, and some 50 M with five `if`s
/// before.
const BELOW_IFS_LIMITS: [u64; 2] = [3_500_000, 500_000];

/// The innermost `match` is to be lifted, so no failure of what is around it was
/// known to be one that had been found: each `if` was tried as plain calls and
/// run, twice, and had all below it checked again each time. So was one whose
/// other arm is a `?`, for the goal it leaves (SW-9449).
#[test]
fn a_wrong_step_below_ifs_costs_no_factor_for_each_if() {
    for arm in ["noneStale x0 held", "?"] {
        let added = [1, 5].map(|ifs| {
            let above = format!("    if held: x0 ∈ stale then {arm}\n").repeat(ifs);
            let program = BELOW_IFS.replace("    -- ABOVE\n", &above);
            let (_, added, errors) = cost(&program, BELOW_IFS_MISTAKE);
            let told = "E-UNKNOWN-FIELD: `Eq` has no field or function `left`";
            assert_eq!(errors, [told]);
            added
        });
        let [first, each] = BELOW_IFS_LIMITS;
        assert!(
            added[0] < first && added[1] < first + 4 * each,
            "below 1 and 5 `if`s with `{arm}` the mistake adds {added:?} steps, over {first} and \
             {each} for each `if` more"
        );
    }
}

/// A proof that a parser reads brackets, with the mistake below two `let`s that
/// take a lemma's result apart.
const BELOW_LETS: &str = include_str!("failed_arm_cost/below_lets.sw");

/// That mistake, and what was meant.
const BELOW_LETS_MISTAKE: [&str; 2] = ["(_ => self())", "(_ => Minus self())"];

/// The most steps the mistake may add, in the proof as it is and with
/// `decreasing`: 99 M after SW-9426, 150 M before it, 172 M before SW-9419 and
/// 504 M before SW-9405; and 35 M, 51 M, 62 M and 217 M.
const BELOW_LETS_LIMITS: [u64; 2] = [115_000_000, 42_000_000];

/// The `.value` given to the lemma is unknown still in the types of what the
/// `let`s bind, so no failure below them was known to be one that had been found
/// (SW-9405), nor any in a definition with `decreasing` (SW-9382). And its
/// `cases` stands for a `match` that is lifted only once the body is checked,
/// which kept each failure of the first check from being known (SW-9419).
///
/// The proof is checked once more with no type argument given from what a call
/// is expected to be, and once more without variables checked first. What fails
/// in the same way without either was found again each time (SW-9426).
///
/// With `decreasing` the mistake is told where it is too (SW-9420).
#[test]
fn a_mistake_below_lets_that_take_a_result_apart_is_found_in_a_few_checks() {
    let recursive = BELOW_LETS.replace(
        "read rest e :=\n",
        "read rest e\n    decreasing read.length\n:=\n",
    );
    assert_ne!(recursive, BELOW_LETS);
    let told = "`let x := key \"-\"; self ()` here, but `negative self` is expected";
    for (program, limit) in [BELOW_LETS, &recursive].into_iter().zip(BELOW_LETS_LIMITS) {
        let (right, added, errors) = cost(program, BELOW_LETS_MISTAKE);
        assert_eq!(errors, [format!("E-TYPE-MISMATCH: {told}")]);
        assert!(
            added < limit,
            "the mistake adds {added} steps to {right}, over {limit}"
        );
    }
}

/// The same with a mistake that runs the parser inside a call: each failure
/// then notes what the row of the lambda around it lacks, and none that did was
/// known to be one that had been found. It adds 103 M steps, 155 M before SW-9426
/// and 361 M before SW-9419.
#[test]
fn a_mistake_that_notes_a_lambdas_row_is_found_in_a_few_checks() {
    let [mistake, right] = BELOW_LETS_MISTAKE;
    let inside = "(_ => Minus (Minus self()))";
    let program = BELOW_LETS.replace(mistake, inside);
    let (right, added, errors) = cost(&program, [inside, right]);
    assert_eq!(
        errors,
        [
            "E-TYPE-MISMATCH: `let x := key \"-\"; Minus (Minus (self ()))` here, but \
             `negative self` is expected"
        ]
    );
    assert!(
        added < 120_000_000,
        "the mistake adds {added} steps to {right}"
    );
}

/// Steps inside each other that each take a test fact, `xs.contains n = True`,
/// given a proof of `n ∈ xs` that it is built from.
const BUILDS: &str = r#"import Std (List, Nat)

theorem step ∀ (n: Nat) (xs: List Nat) (goal: Prop) (found: xs.contains n = True) (rest: goal): goal := rest

theorem each ∀ (goal: Prop) (rest: ∀ (k: Nat) => goal): goal := rest 0

theorem chain ∀ (n m: Nat) (xs: List Nat) (isIn: n ∈ xs) (le: n ≤ m): n ≤ m + 1 :=
  each _ (k =>
    each _ (k =>
      each _ (k =>
        each _ (k =>
          each _ (k =>
            each _ (k =>
              step n xs _ isIn (
                step n xs _ isIn (
                  step n xs _ isIn (
                    step n xs _ isIn (
                      step n xs _ isIn (
                        step n xs _ isIn (
                          step n xs _ isIn (
                            step n xs _ isIn (
                              le))))))))))))))
"#;

/// That each fact was built is noted, for an error inside one, and no failure
/// that had noted it was known to be one that had been found. Nor was any in the
/// right proof, which is checked once more for each fact, and fails at the next.
/// The right proof takes 0.80 M steps, and took 1.15 M (SW-9358).
#[test]
fn a_mistake_beside_facts_that_are_built_is_found_in_a_few_checks() {
    let (right, added, errors) = cost(BUILDS, ["  le))", "  arithmetic))"]);
    assert_eq!(errors, ["E-TYPE-MISMATCH: type mismatch"]);
    assert!(
        right < 950_000,
        "the right proof takes {right} steps, and the mistake {added} more"
    );
}

/// A `match` checked once for its first wrong arm (SW-8761) still has the
/// others' mistakes reported, and is checked again where its goal's unknown
/// was looked at under another name: `v3`'s type comes to be an unknown that
/// solved the one made for it.
#[test]
fn a_match_not_checked_again_reports_every_wrong_arm() {
    let two = r#"import Std (Emit, List, Nat, Option, State)

def two (o: Option Nat) (xs: List Nat): {Emit Text} Nat :=
  let f := () =>
    Emit.emit "line"
    match o with
      | None => 1 + "text"
      | Some n => xs.nope
  f ()
"#;
    let renamed = r#"import Std (Emit, List, Nat, Option, State)

def renamed (c: Bool) (n: Nat) (xs: List Nat) (o: Option Nat): {State Nat, Emit Text} Bool :=
  let v1 := v3 =>
    match v3 with
      | None =>
        State.put 1
        let v30 := (v32: Nat) => 1
        match c with
          | True =>
            let v38 := () => "a"
            xs.isEmpty
          | False => "a"
      | Some v10 =>
        let v40 := () =>
          match xs with
            | [] => o
            | [v43, ..v44] => Some n
        xs.isEmpty
  c
"#;
    let found = stitchwort_driver::driver::par_map(STACK, &[()], |()| {
        let mut session = session();
        let mark = session.mark();
        [two, renamed].map(|text| {
            let errors = load(&mut session, text).1;
            session.rewind(&mark);
            errors
        })
    })
    .remove(0);
    assert_eq!(
        found,
        [
            vec![
                "E-TYPE-MISMATCH: `+` works on `Nat`, `Int`, `Float` and `Rat`",
                "E-UNKNOWN-FIELD: `List` has no field or function `nope`"
            ],
            vec![
                "E-TYPE-MISMATCH: type mismatch",
                "E-TYPE-MISMATCH: type mismatch"
            ],
        ]
    );
}

/// A wrong `let` above twenty right lines with a `match` each: the lines are
/// looked at once after it failed. The look at whether each of their arms could
/// be left out isn't part of that: with it, a wrong `let a` took 34 M steps and
/// the right program 2.7 M (SW-8949). Now it takes 0.9 M, and 1.1 M with a
/// pattern.
#[test]
fn the_lines_below_a_wrong_let_are_looked_at_once() {
    let lines: String = (0..20)
        .map(|i| {
            format!(
                "  let v{i} := match xs.map (x => x + {i}) with\n    | [] => n + {i}\n    \
                 | [y, ..rest] => if y < {i} then rest.length else y\n"
            )
        })
        .collect();
    let sum: Vec<String> = (0..20).map(|i| format!("v{i}")).collect();
    let steps = stitchwort_driver::driver::par_map(STACK, &[()], |()| {
        let mut session = session();
        load(&mut session, "import Std (List, Nat)\n");
        let mark = session.mark();
        ["a", "(a, b)"].map(|names| {
            let text = format!(
                "import Std (List, Nat)\n\ndef big (n: Nat) (xs: List Nat): Nat :=\n  \
                 let {names} := n.nope\n{lines}  {}\n",
                sum.join(" + ")
            );
            let (steps, errors) = load(&mut session, &text);
            assert_eq!(
                errors,
                ["E-UNKNOWN-FIELD: `Nat` has no field or function `nope`"]
            );
            session.rewind(&mark);
            steps
        })
    })
    .remove(0);
    println!("steps to fail: {steps:?}");
    assert!(steps.iter().all(|&took| took < 3_000_000), "{steps:?}");
}

/// Right programs that check only the second way (SW-8761), whose first way
/// fails after both kinds of question that aren't noted as looks: whether the
/// goal mentions the `()` of a thunk, and what form a type has.
#[test]
fn a_type_that_depends_on_what_is_matched_is_still_tried_both_ways() {
    let right = r#"import Std (Bool, Emit, Nat, Option)

def alone [a: () → Type] (o: (u: ()) → Option (a u)): Nat := 1

def take [a: Type] (o: Option a): Nat := 1

def underUnit [f: () → Nat → Type] (g: (u: ()) → (m: Nat) → f u m) (n: Nat): Nat :=
  alone (() => match n with
    | 0 => Some (g () 0)
    | Succ k => Some (g () (Succ k)))

def afterForms [f: Nat → Type] (g: (m: Nat) → f m) (b: Bool) (n: Nat): Nat :=
  take (match n with
    | 0 => Some (if b then g 0 else g 0)
    | Succ k =>
      let later := (o: Option Nat) =>
        Emit.emit "line"
        match o with
          | None => 1
          | Some w => w + n
      Some (let same := g (Succ k); same))
"#;
    let errors =
        stitchwort_driver::driver::par_map(STACK, &[()], |()| load(&mut session(), right).1)
            .remove(0);
    assert_eq!(errors, Vec::<String>::new());
}
