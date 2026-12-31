//! Errors that a signature makes certain end the search for another way to
//! check a declaration (`signature_types.rs` in the elaborator).

use stitchwort_driver::driver::Session;

const NAMES: &str = "\
type House = { stock: Nat }

def pick (o: Option Nat): Nat := match o with
  | None => 0
  | Some a => a

def Goal (n: Nat): Prop := n = n
";

/// Theorem `name`, with a parameter `parameter`, and `line` under `depth`
/// named `match`es, each checked again in another way where it fails.
fn nested(depth: usize, name: &str, parameter: &str, line: &str) -> String {
    let mut theorem = format!("theorem {name} ∀ (o: Option Nat) {parameter}: Goal (pick o) :=\n");
    let mut indent = String::from("  ");
    for n in 0..depth {
        theorem += &format!("{indent}match same{n}: o with\n{indent}  | None => byComputing\n");
        theorem += &format!("{indent}  | Some a{n} =>\n");
        indent += "    ";
    }
    theorem + &format!("{indent}{line}\n{indent}byComputing\n")
}

/// The steps to check `program`, and the codes of its errors.
fn steps(session: &mut Session, program: &str) -> (u64, Vec<&'static str>) {
    let before = session.elab.kernel.machine.budget.total_work();
    let errors = session.load("nested.sw", program).err().unwrap_or_default();
    let steps = session.elab.kernel.machine.budget.total_work() - before;
    (steps, errors.iter().map(|e| e.code).collect())
}

/// How many more steps `program` takes under six `match`es than under two, so
/// without what telling an error costs. Its errors are `codes`. `program`
/// also takes the ending of its names, which a session has once each.
fn growth(session: &mut Session, program: impl Fn(&str, usize) -> String, codes: &[&str]) -> u64 {
    // The first checks what the program uses of the library.
    steps(session, &program("First", 2));
    let (shallow, found) = steps(session, &program("Shallow", 2));
    assert_eq!(found, codes);
    let (deep, found) = steps(session, &program("Deep", 6));
    assert_eq!(found, codes);
    println!("{shallow} steps under two matches, {deep} under six");
    deep - shallow
}

/// That `wrong` grows at most half as fast again as the theorem that it is but
/// for its one wrong line: the lines below that are looked at once more, to tell
/// of their mistakes. Checked in every way, it grows more than twice as fast.
fn ends_at_once(wrong: impl Fn(&str, usize) -> String, codes: &[&str]) {
    let line = "let same: house.stock = house.stock := byComputing";
    ends_at_once_beside("(house: House)", line, wrong, codes);
}

/// [`ends_at_once`], where the theorem that `wrong` is but for its one line has
/// the parameter `parameter` and the line `line`.
fn ends_at_once_beside(
    parameter: &str,
    line: &str,
    wrong: impl Fn(&str, usize) -> String,
    codes: &[&str],
) {
    let mut session = Session::new();
    assert!(session.load("names.sw", NAMES).is_ok());
    let right = |name: &str, depth| nested(depth, &format!("right{name}"), parameter, line);
    let right = growth(&mut session, right, &[]);
    let wrong = growth(&mut session, wrong, codes);
    assert!(
        2 * wrong < 3 * right,
        "wrong: {wrong} more steps, right: {right}"
    );
}

/// A pattern that takes apart a value of a type that failed is wrong in every
/// way, where the value's signature says the type (SW-8848).
#[test]
fn a_pattern_on_a_type_that_failed_ends_the_search() {
    let wrong = |name: &str, depth| {
        let short = format!("def Short{name} (n: Nat): Prop := ∃ (x ∈ [n]) => x.nope = 0");
        let parameter = format!("(needed: ∀ (k: Nat) => k = 0 → Short{name} k)");
        let line = "let (x, there, no) := needed 0 byComputing";
        let theorem = nested(depth, &format!("waits{name}"), &parameter, line);
        format!("{short}\n\n{theorem}")
    };
    ends_at_once(wrong, &["E-UNKNOWN-FIELD"]);
}

/// So is a field that the receiver's data type hasn't, where its signature
/// says the type (SW-8849).
#[test]
fn a_missing_field_of_a_written_type_ends_the_search() {
    let line = "let same: house.onHand = 0 := byComputing";
    let wrong = |name: &str, depth| nested(depth, &format!("misses{name}"), "(house: House)", line);
    ends_at_once(wrong, &["E-UNKNOWN-FIELD"]);
}

/// So is one of a dot call, where signatures say the type of what the call is on
/// and what its function gives (SW-9297).
#[test]
fn a_missing_field_of_a_dot_call_ends_the_search() {
    for (parameter, on) in [
        ("(house: House)", "house.stock"),
        ("(xs: List Nat)", "(xs.map (+ 1))"),
    ] {
        let right = format!("let same: {on} = {on} := byComputing");
        let line = format!("let same: {on}.onHand = 0 := byComputing");
        let wrong = |name: &str, depth| nested(depth, &format!("misses{name}"), parameter, &line);
        ends_at_once_beside(parameter, &right, wrong, &["E-UNKNOWN-FIELD"]);
    }
}
