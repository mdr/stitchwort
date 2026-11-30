-- expect-error: E-TYPE-MISMATCH
-- expect-warning: W-MATCH-NOT-FOUND
-- A `match` in a lambda passed to a lemma under a `let` with no type
-- (SW-5233, from AoC 2018 day 3's `Fabric` proofs): nothing outside the
-- lambda says what `List.countNone`'s predicate is, so the lambda's goal is
-- `?p x = False`. The `match` finds nothing in it, and its first arm's
-- `byComputing` makes `?p x` be `False`: the `let` holds
-- `xs.count (x => False) = 0`, and the error lands where it is used. The
-- warning points at the `match` and says what the arm chose.
import Std (Bool, List, Nat, Void)

theorem noneBig ∀ (xs: List Nat) (found: xs.find (x => 10 ≤ x) = None): xs.count (x => 10 ≤ x) = 0 :=
  let none := List.countNone xs _ (x member =>
    match big: 10 ≤ x with
      | False => byComputing
      | True => (List.findNoneNotMem xs (x => 10 ≤ x) x big member found).impossible)
  none

-- The same inside a `match` on `find`, as AoC 2018 day 3's
-- `coveredSomewhere` was first written.
type Box = { low: Nat, high: Nat }

def Box.holds (box: Box) (x: Nat): Bool := box.low ≤ x && x < box.high

theorem heldSomewhere ∀ (boxes: List Box) (x: Nat)
    (some: 0 < boxes.count (.holds x)):
    ∃ (box: Box) => box ∈ boxes ∧ box.holds x :=
  match f: boxes.find (.holds x) with
    | Some box =>
      let (held, member) := List.findSome boxes (.holds x) box f
      (box, member, held)
    | None =>
      let none := List.countNone boxes _ (box member =>
        match held: box.holds x with
          | False => byComputing
          | True => (List.findNoneNotMem boxes (.holds x) box held member f).impossible)
      (arithmetic [some, none]: Void).impossible

-- With the predicate written out the goal is known, and nothing warns.
theorem noneBigWritten ∀ (xs: List Nat) (found: xs.find (x => 10 ≤ x) = None): xs.count (x => 10 ≤ x) = 0 :=
  let none := List.countNone xs (x => 10 ≤ x) (x member =>
    match big: 10 ≤ x with
      | False => byComputing
      | True => (List.findNoneNotMem xs (x => 10 ≤ x) x big member found).impossible)
  none

-- A program, not a proof: the `match`'s type is an unknown its arms fill
-- in, as they should, and nothing warns.
def bands (xs: List Nat): List Nat := xs.map (x =>
  match 10 ≤ x with
    | True => 1
    | False => 0)
