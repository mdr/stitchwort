-- A `_` that what the two sides compute to says wrongly, or not at all, is
-- worked out from the arguments of the calls as written (SW-9289, SW-9290).
import Std (IO, List, Nat, byDecision)

def weigh (xs: List Nat): Nat := (xs.filter (> 3)).sumBy (+ 1)

-- `weigh [x, ..rest]` computes to a sum over `rest` that has taken `x` already.
theorem weighIsOneSum ∀ (x: Nat) (rest: List Nat):
    weigh [x, ..rest] = [x, ..rest].sumBy (n => if n > 3 then n + 1 else 0) :=
  List.sumByFilter _ (+ 1) (> 3)

theorem inAStep ∀ (x: Nat) (rest: List Nat): weigh [x, ..rest] = [x, ..rest].sumBy (n => if n > 3 then n + 1 else 0) :=
  calc weigh [x, ..rest]
    _ = ([x, ..rest].filter (> 3)).sumBy (+ 1) := byComputing
    _ = [x, ..rest].sumBy (n => if n > 3 then n + 1 else 0) := List.sumByFilter _ (+ 1) (> 3)

-- A rule's `_` is, from the call that `weigh [x, ..rest]` is defined as (SW-9298).
theorem byRewriting ∀ (x: Nat) (rest: List Nat):
    weigh [x, ..rest] = [x, ..rest].sumBy (n => if n > 3 then n + 1 else 0) :=
  rewrite List.sumByFilter _ (+ 1) (> 3)

-- The `match` finds its expressions in the goal, which says what the two `_`s
-- are though `xs.drop 1` isn't a variable.
theorem countDrop ∀ (xs: List Nat) (n: Nat):
    (xs.drop 1).count (x => n ≤ x && x < 10) = (xs.drop 1).count (x => x < 10 && n ≤ x) :=
  List.countCongMem (xs.drop 1) _ _ (x _ =>
    match n ≤ x, x < 10 with
      | True, True => byComputing
      | True, False => byComputing
      | False, True => byComputing
      | False, False => byComputing)

-- `(0 ..< 5).all (< 9)` computes to `True`, which says neither list nor test.
theorem small: (0 ..< 5).all (< 9) := byComputing

theorem below ∀ (n: Nat) (inside: n ∈ 0 ..< 5): n < 9 := (List.allMember _ _ small n inside).read

type Low = { value: Nat, low: value < 9 }

def lowOf (n: Nat) (inside: n ∈ 0 ..< 5): Low := { value = n, low = (List.allMember _ _ small n inside).read }

def main (): {IO} () := IO.print "${(lowOf 3 byDecision).value}"
