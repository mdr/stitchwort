namespace Probe

import Std (Nat, Text, Fail, Effect)

def readAge (text: Text): {Fail} Nat := Fail.fail "not yet"

-- `check` accepts this; with a `Text` parameter (not a `Nat`) `stitchwort audit search-panic.sw` panics (E-INTERNAL) in the
-- counterexample search: "attempt to calculate the remainder with a divisor of zero",
-- crates/elab/src/counterexample/inputs.rs:191. The statement computes to
-- `∀ (y: Std.Empty) => y.absurd < 150`, so the search is asked for a value of an empty type.
theorem readAgeSpec ∀ (text: Text): Effect.Always (age => age < 150) (readAge text) := y => match y with | ()
