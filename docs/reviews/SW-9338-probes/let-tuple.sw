-- `let (first, others) := (…)` forgets what the two names stand for; the
-- message says only that the two sides aren't equal.
import Std (List)

theorem apart ∀ (pair: (Nat, Nat)): pair = (pair.fst, pair.snd) :=
  let (first, second) := (pair.fst, pair.snd)
  let whole: pair = (first, second) := byComputing
  whole

theorem single ∀ (pair: (Nat, Nat)): pair = (pair.fst, pair.snd) :=
  let first := pair.fst
  let second := pair.snd
  let whole: pair = (first, second) := byComputing
  whole
