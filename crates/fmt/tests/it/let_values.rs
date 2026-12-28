//! `let x := e; body` with every value `e` that is open to the right (a
//! `match`, an `if`, a lambda, a `calc`, a handler, …), nested in each
//! other. The `;` belongs to the `let` only as long as no line of the value
//! starts a block at its end, where the parser would read the `;` as a
//! sequence's inside that block (SW-8952). A comment in the value breaks
//! lines of its own there (SW-8960), and an `else` or a `calc`'s steps may not
//! be left of the line their `if` or `calc` is on (SW-8964). Each program must
//! format to the same program, and to itself the second time.

use stitchwort_fmt::printer::gate;

/// Forms that end in an expression, `@`, which takes in all that follows. A
/// `calc`'s steps stand at `#`, further right the deeper it is nested.
const FORMS: [&str; 26] = [
    "match a with | None => @",
    "match a with | Some n => n | None => @",
    "match LONG a, LONG b, LONG c with | Some n, _, _ => LONG n | None, _, _ => @",
    "match induct (f a) with | f1 => p | f2 n ih => @",
    "match reify t with | return x => x | op x, k => @",
    "handle f () with | return x => x | fail e, k => @",
    "match | Some n => n | None => @",
    "match some | Some n => n | None => @",
    "matches | Some n => n | None => @",
    "if c then 1 else @",
    "if c then 1 else if d then 2 else @",
    "if LONG c then LONG a else @",
    "x => @",
    "(k: Nat) => @",
    "∀ (k: Nat) => @",
    "∃ (k: Nat) => @",
    "Nat → @",
    "1 + match a with | None => @",
    "xs |> ys => @",
    "rewrite h then @",
    "rewrite LONG a, <- LONG b, LONG c at LONG d then @",
    "rewrite repeatedly [h, k] then @",
    "cases x, y then @",
    "byWalking [h] then @",
    "let z := 1; @",
    "calc a\n#_ = b := h\n#_ = d := @",
];

/// What the innermost form ends in: a word, a line that just doesn't fit,
/// and a call whose arguments break.
const ENDS: [&str; 3] = [
    "0",
    "LONG LONG LONG LONG",
    "combine (LONG n) (LONG (n + 1)) (LONG LONG) [LONG, LONG]",
];

/// Where the `let` stands.
const PLACES: [&str; 9] = [
    "def f (n: Nat): Nat :=\n  let y := @;\n  y + 1\n",
    "def f (n: Nat): Nat :=\n  let y: Nat := @;\n  y + 1\n",
    "def f (n: Nat): Nat :=\n  let (y, z) := @;\n  y + 1\n",
    "def f (n: Nat): Nat :=\n  let y <- @;\n  y + 1\n",
    "def f (n: Nat): Nat :=\n  g n; let y := @; y + 1\n",
    "def f (n: Nat): Nat := g (let y := @; y + 1)\n",
    "def f (n: Nat): Nat := match n with\n  | Zero => let y := @; y + 1\n  | Succ m => 2\n",
    "def f (n: Nat): Nat :=\n  let a := 1\n  let y := @; y + a\n",
    "theorem f (n: Nat): (let y := @; y = 1) := h\n",
];

/// Formats the program twice; what went wrong, if anything did.
fn problem(text: &str) -> Option<String> {
    match gate(text) {
        Err(error) => Some(error.to_string()),
        Ok(gate) => match gate.check {
            Err(difference) => Some(difference),
            Ok(()) if !gate.idempotent => Some(format!("not stable:\n{}", gate.text)),
            Ok(()) => None,
        },
    }
}

#[test]
fn a_let_value_open_to_the_right_keeps_its_semicolon() {
    let step = |form: &str, depth: usize| form.replace('#', &" ".repeat(8 + 2 * depth));
    let mut values = Vec::new();
    for outer in FORMS {
        values.push(step(outer, 0));
        for inner in FORMS {
            values.push(step(outer, 0).replace('@', &step(inner, 1)));
        }
    }
    let mut failures = Vec::new();
    let mut count = 0;
    for value in &values {
        for end in ENDS {
            for place in PLACES {
                let text = place
                    .replace('@', &value.replace('@', end))
                    .replace("LONG", &"longName".repeat(4));
                count += 1;
                if let Some(problem) = problem(&text) {
                    failures.push(format!("{text}{problem}\n"));
                }
            }
        }
    }
    assert!(
        failures.is_empty(),
        "{} of {count} programs fail, the first:\n{}",
        failures.len(),
        failures[..failures.len().min(5)].join("\n"),
    );
}

/// A value that ends in a block of several lines: only a `;` on a line of
/// its own, left of the block, is the `let`'s.
#[test]
fn a_let_value_ending_in_a_block_keeps_its_semicolon_left_of_the_block() {
    let mut failures = Vec::new();
    for head in [
        "",
        "match a with\n    | None =>",
        "match a with\n    | Some n => n\n    | None => match b with\n      | None =>",
        "if c then 1 else",
        "x =>",
        "∀ (k: Nat) =>",
        "rewrite h then",
        "let w := 2;",
    ] {
        for (open, close) in [("\n  ", ""), (" g (", ")")] {
            let text = format!(
                "def f (n: Nat): Nat :={open}let y := {head}\n        let z := 1\n        z\n    ; y + 1{close}\n"
            );
            if let Some(problem) = problem(&text) {
                failures.push(format!("{text}{problem}\n"));
            }
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

/// What stands in a value with a comment in it.
const COMMENTED: [&str; 14] = [
    "match a with | None => @",
    "match a with | Some n => n | None => @",
    "if c then 1 else @",
    "if c then 1 else if d then 2 else @",
    "x => @",
    "(k: Nat) => @",
    "∀ (k: Nat) => @",
    "Nat → @",
    "1 + @",
    "rewrite h then @",
    "cases x, y then @",
    "let z := 1; @",
    "calc a\n#_ = b := h\n#_ = d := @",
    "g (n => n) @",
];

/// Every place between two words of a value, with a comment there: after the
/// word on its line, or on a line of its own. A comment ends the line, so the
/// next word starts one, in column 20, right of all but a nested `calc`'s
/// steps. What the parser refuses as written is left out.
#[test]
fn a_let_value_with_a_comment_in_it_keeps_its_semicolon() {
    let step = |form: &str, depth: usize| form.replace('#', &" ".repeat(8 + 2 * depth));
    let places = [PLACES[0], PLACES[5]];
    let mut failures = Vec::new();
    let mut count = 0;
    for outer in COMMENTED {
        for inner in COMMENTED {
            let value = step(outer, 0).replace('@', &step(inner, 1));
            for place in places {
                let text = place.replace('@', &value.replace('@', "k"));
                let start = place.find('@').expect("a place for the value");
                let end = text.rfind(';').expect("the `let`'s `;`");
                let gaps = text.match_indices(' ').map(|(at, _)| at);
                for gap in gaps.filter(|at| (start - 1..end).contains(at)) {
                    for comment in [" -- c\n", "\n-- c\n"] {
                        let (before, after) = text.split_at(gap);
                        let text = format!("{before}{comment}{}{after}", " ".repeat(20));
                        if matches!(gate(&text), Err(stitchwort_fmt::Error::Refused(_))) {
                            continue;
                        }
                        count += 1;
                        if let Some(problem) = problem(&text) {
                            failures.push(format!("{text}{problem}\n"));
                        }
                    }
                }
            }
        }
    }
    assert!(count > 2000, "only {count} programs parse as written");
    assert!(
        failures.is_empty(),
        "{} of {count} programs fail, the first:\n{}",
        failures.len(),
        failures[..failures.len().min(5)].join("\n"),
    );
}

/// A `_` in a `calc` step's proof with a relation after it: on a line of its
/// own it would be the next step (SW-8964).
#[test]
fn a_hole_before_a_relation_in_a_calc_step_starts_no_line() {
    let mut failures = Vec::new();
    for head in [
        "",
        "x =>",
        "if c then 1 else",
        "rewrite h then",
        "∃ (k: Nat) =>",
        "h ->",
        "if c then",
    ] {
        for relation in ["=", "≤", "<->", "=="] {
            for tail in ["k", "LONG LONG LONG LONG"] {
                for comment in ["", " -- c\n       "] {
                    let close = if head == "if c then" { " else 1" } else { "" };
                    let text = format!(
                        "def t (h: P): P := calc a\n  _ = b := {head} _{comment} {relation} {tail}{close}\n  _ = c := h\n"
                    )
                    .replace("LONG", &"longName".repeat(4));
                    if matches!(gate(&text), Err(stitchwort_fmt::Error::Refused(_))) {
                        continue;
                    }
                    if let Some(problem) = problem(&text) {
                        failures.push(format!("{text}{problem}\n"));
                    }
                }
            }
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}
