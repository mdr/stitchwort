//! Guards the checker steps of `examples/accept/cong-dictionary-found-late.sw`:
//! an `Eq.cong` whose function's dictionaries (`Add.zero`,
//! `VectorSpace.scale` over a vector space carried along an isomorphism)
//! are still to be found when its equation is compared with the one
//! expected, which computes in full to `Rat` records. That comparison
//! used to fail only after reading both sides to the end, before the
//! dictionaries were found and it was compared again (SW-6315): 62 M
//! steps for the file, against 5 M once a comparison past a cap finds them
//! first.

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
    if let Err(ds) = session.load("dictionary_found_late_cost.sw", text) {
        let text: String = ds
            .iter()
            .map(|d| format!("{}: {}\n", d.code, d.message))
            .collect();
        panic!("the program doesn't check:\n{text}");
    }
    session.elab.kernel.machine.budget.total_work() - before
}

#[test]
fn a_dictionary_found_late_is_found_before_reading_both_sides() {
    let path = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../examples/accept/cong-dictionary-found-late.sw"
    );
    let program = std::fs::read_to_string(path).expect("read the example");
    let steps = stitchwort_driver::driver::par_map(STACK, &[program], |program| {
        let mut session = Session::for_stack(STACK);
        let warm = load(&mut session, WARM_UP);
        println!("warm-up: {warm} steps");
        load(&mut session, program)
    })[0];
    println!("cong-dictionary-found-late.sw: {steps} steps");
    assert!(
        steps < 20_000_000,
        "the example took {steps} steps, over 20 M (5 M after SW-6315, 62 M before)"
    );
}
