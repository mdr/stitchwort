//! Native code makes the machine's array copies for the cost model's probe
//! shapes (SW-7291). The CLI test `copy_model` (`crates/cli/tests/running`)
//! checks the cost model's charge against the machine's copy count; this
//! one runs the same probe programs natively and requires the same count
//! from native code, which `run --profile` can't report (its native profile
//! has no copy counter, so the in-process one is read here, as in
//! `arrays.rs`).

use crate::common::*;
use stitchwort_driver::driver::with_stack;
use stitchwort_rt::{array_copies, reset_array_copies};

const PROBE: &str = include_str!("../../../cli/tests/running/copy_model/copy_model.sw");

/// The probe's case names: the first word of each `test "<case> charged N"`.
fn cases() -> Vec<String> {
    let cases: Vec<String> = PROBE
        .lines()
        .filter_map(|line| {
            let name = line.strip_prefix("test \"")?;
            let mut words = name.split_whitespace();
            let case = words.next()?;
            (words.next()? == "charged").then(|| case.to_string())
        })
        .collect();
    assert!(!cases.is_empty(), "no `charged` tests in the probe");
    cases
}

/// The probe without its `test` lines (the cost model's side, which the CLI
/// test checks), with a `main` running `case` at a size the optimiser can't
/// know, as the CLI test's `machine_copies` does.
fn program(case: &str) -> String {
    let probe: String = PROBE
        .lines()
        .filter(|line| !line.starts_with("test "))
        .map(|line| format!("{line}\n"))
        .collect();
    let (first, rest) = case.split_at(1);
    format!(
        "{probe}\ndef main(): {{IO}} () :=\n  let args := IO.args()\n  \
         IO.print (if run{}{rest} (size + args.length) then \"ok\" else \"wrong\")\n",
        first.to_uppercase()
    )
}

#[test]
fn copy_model_native_copies_match_machine_copies() {
    let wrong = with_stack(STACK, || {
        let mut wrong = Vec::new();
        for case in cases() {
            let (program, limits) = lowered(&program(&case));
            reset_array_copies();
            let machine = on_machine(&program, limits);
            let machine_copies = array_copies();
            reset_array_copies();
            let (native, notes) = native(&program, limits, false);
            let native_copies = array_copies();
            if !ran_natively(&notes) {
                wrong.push(format!("{case}: nothing ran natively: {notes:#?}"));
            } else if machine.0.trim() != "ok" || native.0.trim() != "ok" {
                wrong.push(format!(
                    "{case}: printed {:?} on the machine and {:?} natively",
                    machine.0, native.0
                ));
            } else if native_copies != machine_copies {
                wrong.push(format!(
                    "{case}: the machine made {machine_copies:?}, native code {native_copies:?}"
                ));
            }
            // `usedLater` changes an array its caller still holds: one copy
            // on each, so a counter that read zero everywhere would fail.
            if case == "usedLater" && native_copies.count != 1 {
                wrong.push(format!("usedLater: native code counted {native_copies:?}"));
            }
        }
        wrong
    });
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}
