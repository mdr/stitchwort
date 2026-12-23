//! A body too big to compile the usual way (SW-2557): a long list literal,
//! each element a call and all of them held in registers until the list
//! is built. Keeping its registers in Cranelift variables made every error
//! exit write each one out, so its code grew with elements times calls (a
//! 20,000-element list took over 100 s and 18 GB before it was stopped).
//! It now has a register file and is compiled in parts.
//!
//! A large body that nothing it calls leads back to, such as a loop with a
//! long condition, keeps its registers in variables (SW-7644): a register
//! file allocated on each turn ran it 2 to 7 times slower.

use std::fmt::Write;

use crate::common::*;
use stitchwort_driver::driver::with_stack;
use stitchwort_native::n1;
use stitchwort_rt::{Limits, Program, alloc_trace, code};

/// `[step 0, step 1, ...]`, `n` elements, printed.
fn long_list(n: usize) -> String {
    let mut items = String::new();
    for i in 0..n {
        if i > 0 {
            items.push_str(", ");
        }
        let _ = write!(items, "step {i}");
    }
    format!(
        "import Std (List, Nat, Text)\n\n\
         def step (x: Nat): Nat := x * 7 + 3\n\n\
         def results: List Nat := [{items}]\n\n\
         def main(): {{IO}} () := IO.print (results |> List.map (n => n.toText) |> Text.join ',')\n"
    )
}

/// The number after `prefix` in the note on what ran natively.
fn noted(notes: &[String], prefix: &str) -> f64 {
    let note = notes.iter().find(|n| n.contains(prefix)).expect("the note");
    let rest = &note[note.find(prefix).expect("in the note") + prefix.len()..];
    let end = rest
        .find(|c: char| !c.is_ascii_digit() && c != '.')
        .unwrap_or(rest.len());
    rest[..end].parse().expect("a number")
}

#[test]
fn a_long_list_literal_compiles_quickly_in_small_frames() {
    with_stack(STACK, || {
        let (program, limits) = lowered(&long_list(1500));
        let machine = on_machine(&program, limits);
        let (native, notes) = native(&program, limits, false);
        assert!(ran_natively(&notes), "{notes:#?}");
        assert_eq!(native, machine);
        // Kept in variables, the body's frame grew with its registers
        // (11 KB at 300 elements) and its compile time with their square
        // (0.9 s at 300); now neither depends on the list's length.
        let frame = noted(&notes, "frames of at most ");
        assert!(frame < 8192.0, "{frame} bytes: {notes:#?}");
        let ms = noted(&notes, "compiled in ");
        assert!(ms < 20_000.0, "{ms} ms: {notes:#?}");
    });
}

#[test]
fn a_long_list_literal_stops_where_the_machine_does_and_frees_everything() {
    with_stack(STACK, || {
        let (program, limits) = lowered(&long_list(700));
        for steps in [1, 40, 350, 699] {
            let limits = Limits { steps, ..limits };
            let expected = on_machine(&program, limits);
            alloc_trace::start();
            let (ran, notes) = native(&program, limits, false);
            let trace = alloc_trace::finish();
            assert!(ran_natively(&notes), "{notes:#?}");
            assert_eq!(ran, expected, "at {steps} steps");
            assert_eq!(trace.leaks(), Vec::<u32>::new(), "leaked at {steps} steps");
        }
    });
}

#[test]
fn a_long_list_literal_makes_the_machines_allocation_trace() {
    same_trace(&long_list(700));
}

/// A loop of `turns` turns whose body is a nest of `n` calls of a small
/// helper, each inlined with the closure it is given. `extra` is added to
/// what each turn adds up.
fn deep_nest(n: usize, turns: usize, extra: &str) -> String {
    let mut nest = "9".to_string();
    for i in 0..n {
        nest = format!(
            "{} + unless (j == {i} || n == {}) (u => {nest})",
            i % 5,
            i + 9
        );
    }
    format!(
        "import Std (List)\n\n\
         def unless (b: Bool) (f: () → Nat): Nat := if b then 1 else f ()\n\n\
         def deep (n: Nat): Nat := match n with\n  | 0 => 0\n  | Succ m => 1 + deep m\n\n\
         def loop (i n acc: Nat): Nat := match i with\n  | 0 => acc\n  \
         | Succ j => loop j n (acc + {nest}{extra})\n\n\
         def main(): {{IO}} () :=\n  let n := IO.readAll().length + 3\n  \
         IO.print \"${{loop {turns} n 0}} ${{deep (n + 40)}}\"\n"
    )
}

/// A loop of `turns` turns that tests `n` pairs of comparisons on each.
fn long_condition(n: usize, turns: usize) -> String {
    let parts: Vec<String> = (0..n)
        .map(|i| format!("(j = {} ∧ n = {})", i * 7, i % 3))
        .collect();
    format!(
        "import Std (List)\n\n\
         def deep (n: Nat): Nat := match n with\n  | 0 => 0\n  | Succ m => 1 + deep m\n\n\
         def loop (i n acc: Nat): Nat := match i with\n  | 0 => acc\n  \
         | Succ j => loop j n (if h: {} then acc + 1 else acc)\n\n\
         def main(): {{IO}} () :=\n  let n := IO.readAll().length\n  \
         IO.print \"${{loop {turns} n 0}} ${{deep (n + 40)}}\"\n",
        parts.join(" ∨ ")
    )
}

/// The large bodies of `program` that have a register file.
fn in_files(program: &Program, number_words: bool) -> Vec<String> {
    let image = code::compile(program);
    let large = n1::large_bodies(program, &image, number_words);
    large.into_iter().map(|body| body.symbol).collect()
}

#[test]
fn a_large_loop_keeps_its_registers_in_variables() {
    with_stack(STACK, || {
        let (program, limits) = lowered(&deep_nest(48, 30, ""));
        assert_eq!(in_files(&program, false), Vec::<String>::new());
        let machine = on_machine(&program, limits);
        let (native, notes) = native(&program, limits, false);
        assert!(ran_natively(&notes), "{notes:#?}");
        assert_eq!(native, machine);
        // Its own frame is over 5 KB, but there is one at most, so it
        // doesn't make the program's recursion any shallower.
        let frame = noted(&notes, "frames of at most ");
        assert!(frame < 4096.0, "{frame} bytes: {notes:#?}");
    });
}

#[test]
fn a_large_loop_stops_where_the_machine_does_and_frees_everything() {
    with_stack(STACK, || {
        let mut stopped = 0;
        // With numbers' words counted, the code has the operations' exits:
        // more than the budget allows in the nest, not in the condition.
        for (source, number_words) in [
            (deep_nest(48, 30, ""), false),
            (long_condition(48, 30), true),
        ] {
            let (program, limits) = lowered(&source);
            assert_eq!(in_files(&program, number_words), Vec::<String>::new());
            let limits = Limits {
                number_words,
                ..limits
            };
            let by_steps = [0, 1, 2, 9, 20, 30].map(|steps| Limits { steps, ..limits });
            let by_frames = [0, 1].map(|frames| Limits { frames, ..limits });
            for limits in by_steps.into_iter().chain(by_frames) {
                let expected = on_machine(&program, limits);
                stopped += usize::from(expected.1.is_err());
                alloc_trace::start();
                let (ran, notes) = native(&program, limits, false);
                let trace = alloc_trace::finish();
                assert!(ran_natively(&notes), "{notes:#?}");
                assert_eq!(ran, expected, "at {limits:?}");
                assert_eq!(trace.leaks(), Vec::<u32>::new(), "leaked at {limits:?}");
            }
        }
        assert_eq!(stopped, 16, "every limit is below what the run needs");
    });
    same_trace(&deep_nest(48, 30, ""));
}

/// A large body that may be pending many times has a register file, so that
/// its frames stay small.
#[test]
fn a_large_recursive_body_has_a_register_file() {
    with_stack(STACK, || {
        let (program, limits) = lowered(&deep_nest(60, 6, " + loop j n 0"));
        let files = in_files(&program, false);
        assert!(files.iter().any(|f| f.contains("loop")), "{files:?}");
        let (native, notes) = native(&program, limits, false);
        assert!(ran_natively(&notes), "{notes:#?}");
        assert_eq!(native, on_machine(&program, limits));
        let frame = noted(&notes, "frames of at most ");
        assert!(frame < 4096.0, "{frame} bytes: {notes:#?}");
    });
}

/// Loops of loops, each of the size of the one above: the first few are kept
/// in variables and the rest, past the program's budget for compiling, have
/// register files. So a program's frames stay small however many it nests.
#[test]
fn large_loops_past_the_budget_have_register_files() {
    with_stack(STACK, || {
        let one = deep_nest(48, 2, "");
        let start = one.find("def loop").expect("the loop");
        let end = one.find("def main").expect("main");
        let mut source = one[..start].to_string();
        for k in (0..6).rev() {
            let inner = if k == 5 {
                " + deep (n + 40)".to_string()
            } else {
                format!(" + loop{} 2 n 0", k + 1)
            };
            let own = one[start..end].replace("loop", &format!("loop{k}"));
            source += &own.replacen("(acc + ", &format!("(acc{inner} + "), 1);
        }
        source += &one[end..].replace("loop", "loop0");
        let (program, limits) = lowered(&source);
        let files = in_files(&program, false).len();
        assert!((1..6).contains(&files), "{files} with register files");
        let (native, notes) = native(&program, limits, false);
        assert!(ran_natively(&notes), "{notes:#?}");
        assert_eq!(native, on_machine(&program, limits));
        let frame = noted(&notes, "frames of at most ");
        assert!(frame < 4096.0, "{frame} bytes: {notes:#?}");
    });
}

/// A straight-line body holds its registers once a call, and compiling it
/// with them in variables took gigabytes (700 elements: over 2.5 GB).
#[test]
fn a_large_body_that_is_no_loop_has_a_register_file() {
    with_stack(STACK, || {
        let items: Vec<String> = (0..350)
            .map(|i| format!("n * {} + {i}", i % 7 + 2))
            .collect();
        let (program, _) = lowered(&format!(
            "import Std (List, Nat)\n\n\
             def table (n: Nat): List Nat := [{}]\n\n\
             def main(): {{IO}} () := IO.print \"${{(table IO.readAll().length).sum}}\"\n",
            items.join(", ")
        ));
        let files = in_files(&program, false);
        assert!(files.iter().any(|f| f.contains("table")), "{files:?}");
    });
}
