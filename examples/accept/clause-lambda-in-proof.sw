-- A proof can write a program's clause lambda again: the same lambda is
-- the same function, so `match c:` finds the program's call in a
-- hypothesis and refines it (SW-5213).
import Std (List, Nat, Option)

def firstBig (xs: List (Nat, Nat)): Option Nat := xs.find (match | (a, b) => a < b) |> .map .fst

-- `found` holds `firstBig xs`, whose body has the lambda: the `match`
-- finds it there, so `found` becomes `Some (x, y) |> .map .fst = Some a`
-- and the `None` arm is impossible.
theorem firstBigSound ∀ (xs: List (Nat, Nat)) (a: Nat)
    (found: firstBig xs = Some a):
    ∃ (b: Nat) => (a, b) ∈ xs ∧ a < b :=
  match c: xs.find (match | (a, b) => a < b) with
    | Some (x, y) =>
      let (passes, member) :=
        List.findSome xs
          (match
            | (a, b) => a < b)
          (x, y)
          c
      rewrite <- Option.someInjective found then (y, member, passes)

def firstBigPair (xs: List (Nat, Nat)): Option (Nat, Nat) := xs.find (match | (a, b) => a < b)

-- The program's call in the goal itself.
theorem firstBigPairFoundOrNot ∀ (xs: List (Nat, Nat)): firstBigPair xs = None ∨ firstBigPair xs ≠ None :=
  match c: xs.find (match | (a, b) => a < b) with
    | None => Inl byComputing
    | Some p => Inr (Option.someNotNone p)

-- Here the program's lambda is met inside a lambda of the proof: the first
-- attempt at the body fails, and the next finds the program's call.
theorem noBigMeansNone ∀ (xs: List (Nat, Nat)) (none: firstBigPair xs = None) (a b: Nat): ¬((a, b) ∈ xs ∧ a < b) :=
  (member, less) =>
    match c: xs.find (match | (a, b) => a < b) with
      | None =>
        List.findNoneNotMem xs
          (match
            | (a, b) => a < b)
          (a, b)
          less
          member
          c
