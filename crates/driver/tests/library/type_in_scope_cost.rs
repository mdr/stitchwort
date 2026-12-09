//! Guards the checker steps of `examples/accept/large-type-in-scope-dictionaries.sw`:
//! a hypothesis whose type computes to `Rat` records, about 37K nodes read
//! back, in scope while the statements after it ask for dictionaries. Each
//! dictionary's unknown reads every type in scope back to tell which
//! variables none mentions, and `same`'s was read again for each one
//! (SW-6337, day 7's `equationHolds`): 28 M steps for the file, against
//! 18 M once the answer is kept for the declaration.

use stitchwort_driver::driver::Session;

const STACK: usize = 64 * 1024 * 1024;

/// What the example uses from the library, loaded first so that the
/// library files it needs are checked before the steps are counted.
const WARM_UP: &str = "import Std (Add, Eq, Iso, Neg, Rat, Sub, VectorSpace)
theorem warm ∀ (p q: (Rat, Rat)) (same: p = q):
    Add.zero + VectorSpace.scale (2: Rat) p - q = Add.zero + VectorSpace.scale (2: Rat) q - q :=
  Eq.cong (t => Add.zero + VectorSpace.scale (2: Rat) t - q) same
def warmNeg (p: (Rat, Rat)): (Rat, Rat) := -p
def warmIso: Iso (Rat, Rat) (Rat, Rat) := Iso.refl
";

/// Loads `text` into `session`: the steps it took.
fn load(session: &mut Session, text: &str) -> u64 {
    let before = session.elab.kernel.machine.budget.total_work();
    if let Err(ds) = session.load("type_in_scope_cost.sw", text) {
        let text: String = ds
            .iter()
            .map(|d| format!("{}: {}\n", d.code, d.message))
            .collect();
        panic!("the program doesn't check:\n{text}");
    }
    session.elab.kernel.machine.budget.total_work() - before
}

#[test]
fn a_large_type_in_scope_is_read_back_once_for_its_dictionaries() {
    let path = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../examples/accept/large-type-in-scope-dictionaries.sw"
    );
    let program = std::fs::read_to_string(path).expect("read the example");
    let steps = stitchwort_driver::driver::par_map(STACK, &[program], |program| {
        let mut session = Session::for_stack(STACK);
        let warm = load(&mut session, WARM_UP);
        println!("warm-up: {warm} steps");
        load(&mut session, program)
    })[0];
    println!("large-type-in-scope-dictionaries.sw: {steps} steps");
    assert!(
        steps < 23_000_000,
        "the example took {steps} steps, over 23 M (18 M after SW-6337, 28 M before)"
    );
}
