-- A law that is an `↔` takes its fact through `.forward` or `.backward`, by the
-- side that the fact is a proof of (SW-9410).
-- expect-error: E-NOT-A-FUNCTION
import Std (List, Nat, Option)

theorem ofFilter ∀ (xs: List Nat) (p: Nat → Bool) (x: Nat) (found: x ∈ xs.filter p): x ∈ xs :=
  (List.memFilter found).left

theorem toFilter ∀ (xs: List Nat) (p: Nat → Bool) (x: Nat) (found: x ∈ xs ∧ p x = True): x ∈ xs.filter p :=
  List.memFilter found

theorem listGiven ∀ (xs: List Nat) (p: Nat → Bool) (x: Nat) (found: x ∈ xs.filter p): x ∈ xs :=
  (List.memFilter xs p found).left

theorem givenItsArguments ∀ (f: Nat → Option Nat) (y: Nat) (xs: List Nat) (found: y ∈ xs.filterMap f):
    ∃ (x ∈ xs) => f x = Some y :=
  List.memFilterMap f y xs found

theorem variable ∀ (p q: Prop) (both: p ↔ q) (one: p): q := both one
