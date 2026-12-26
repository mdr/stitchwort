-- expect-error: E-UNSOLVED
-- A `_` in the term after `then` that nothing works out: the error is at the
-- `_`, also where the value split is a call whose `[auto]` argument is still
-- being worked out (it was E-MALFORMED, a bug in the compiler, SW-8689). In
-- `inTheValue` the case printed has a `_` in it: the compiler panicked there.
import Std (Bool, Nat, Option)

def small (most: Nat) [auto fits: most <= 9] (m: Nat): Option Nat := if m == most then None else Some m

def says (found: Option Nat): Bool :=
  match found with
    | None => True
    | Some _ => True

theorem inTheTail ∀ (m: Nat) (rule: Nat → Prop) (good: Bool → Prop) (all: ∀ (b: Nat) => rule b)
    (use: ∀ (b: Nat) => rule b → good True):
    good (says (small 4 m)) :=
  let found := small 4 m
  cases found then (use _ (all _))

theorem inTheValue ∀ (m: Nat) (pick: Nat → Bool): (pick m || True) = pick m :=
  let found := pick _
  cases found then byComputing
