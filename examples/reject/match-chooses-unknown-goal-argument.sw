-- expect-error: E-TYPE-MISMATCH
-- expect-warning: W-MATCH-NOT-FOUND
-- A `match` in a lambda passed to a lemma whose list argument isn't a
-- variable (`xs.drop 1`, SW-5233): the lemma's conclusion isn't compared
-- with the goal first (SW-5220 does that only for `_`s and variables), so
-- the lambda's goal is `?p1 x = ?p2 x`. The `match` finds nothing in it, and
-- its first arm's `byComputing` makes `?p1 x` be `?p2 x`: the call proves
-- that a count equals itself, and the error lands on the call. The warning
-- points at the `match` and says what the arm chose. Checked once more with
-- the goal's predicates (SW-9289), the proof fails all the same: the
-- statement is wrong at 10. A right one is accepted then
-- (`examples/accept/hole-solved-from-the-goals-call.sw`).
import Std (Bool, List, Nat)

theorem countDrop ∀ (xs: List Nat) (n: Nat):
    (xs.drop 1).count (x => n ≤ x && x < 10) = (xs.drop 1).count (x => x < 11 && n ≤ x) :=
  List.countCongMem (xs.drop 1) _ _ (x _ =>
    match n ≤ x, x < 10 with
      | True, True => byComputing
      | True, False => byComputing
      | False, True => byComputing
      | False, False => byComputing)

-- With the predicates written out the goal is known, and nothing warns.
theorem countDropWritten ∀ (xs: List Nat) (n: Nat):
    (xs.drop 1).count (x => n ≤ x && x < 10) = (xs.drop 1).count (x => x < 10 && n ≤ x) :=
  List.countCongMem (xs.drop 1) (x => n ≤ x && x < 10) (x => x < 10 && n ≤ x) (x _ =>
    match n ≤ x, x < 10 with
      | True, True => byComputing
      | True, False => byComputing
      | False, True => byComputing
      | False, False => byComputing)
