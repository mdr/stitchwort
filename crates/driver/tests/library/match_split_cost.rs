//! Guards the checker steps of `examples/accept/match-split-large-hypothesis.sw`:
//! a `match` on a test (`newly.isEmpty`) that a hypothesis's call makes,
//! where the hypothesis computes in full to about 300 K nodes, and
//! `arithmetic` over facts sharing a large stuck call (SW-6314). The
//! `match` used to refine the hypothesis as it computes in full, so its
//! copies and motive were that size, read back a dozen times or more and
//! checked by the kernel: 116 M steps for the file, against 16 M once it
//! is refined with the call opened one step.

use stitchwort_driver::driver::Session;

const STACK: usize = 64 * 1024 * 1024;

/// What the example uses from the library, loaded first so that the
/// library files it needs are checked before the steps are counted.
const WARM_UP: &str = "import Std (Map, Nat, Option, Set)
theorem warm ∀ (a b: Nat) (h: Some a = Some b) (s t: Set Nat) (m: Map Nat (Set Nat)):
    a = b ∧ ((s ∪ t).size * 2 >= (s.difference t).size) = ((m.insert 0 s).size == a) ∨ a + 1 = b + 1 :=
  match e: s.isEmpty with
    | True => Inr (arithmetic [Option.someInjective h])
    | False => Inr (arithmetic [Option.someInjective h])
";

/// Loads `text` into `session`: the steps it took.
fn load(session: &mut Session, text: &str) -> u64 {
    let before = session.elab.kernel.machine.budget.total_work();
    if let Err(ds) = session.load("match_split_cost.sw", text) {
        let text: String = ds
            .iter()
            .map(|d| format!("{}: {}\n", d.code, d.message))
            .collect();
        panic!("the program doesn't check:\n{text}");
    }
    session.elab.kernel.machine.budget.total_work() - before
}

#[test]
fn a_split_on_a_large_hypothesis_stays_cheap() {
    let path = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../examples/accept/match-split-large-hypothesis.sw"
    );
    let program = std::fs::read_to_string(path).expect("read the example");
    let steps = stitchwort_driver::driver::par_map(STACK, &[program], |program| {
        let mut session = Session::for_stack(STACK);
        let warm = load(&mut session, WARM_UP);
        println!("warm-up: {warm} steps");
        load(&mut session, program)
    })[0];
    println!("match-split-large-hypothesis.sw: {steps} steps");
    assert!(
        steps < 40_000_000,
        "the example took {steps} steps, over 40 M (16 M after SW-6314, 116 M before)"
    );
}
