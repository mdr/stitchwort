-- A lambda whose `match` or `if` gives a proposition in one arm and `True` in
-- another gives a proposition, whichever comes first, though a procedure decides
-- the one with `∃` or `∀` over a list: read as a test, `found` wouldn't prove it.
import Std (List, Nat)

def holds (rule: List Nat → Nat → Prop) (ids: List Nat) (n: Nat): Prop := rule ids n

theorem someLast ∀ (ids: List Nat) (id: Nat)
    (found: ∃ (i ∈ ids) => i = id):
    holds
      (given n =>
        match n with
          | 1 => True
          | _ => ∃ (i ∈ given) => i = id)
      ids
      0 :=
  found

theorem someFirst ∀ (ids: List Nat) (id: Nat)
    (found: ∃ (i ∈ ids) => i = id):
    holds
      (given n =>
        match n with
          | 0 => ∃ (i ∈ given) => i = id
          | _ => True)
      ids
      0 :=
  found

theorem someInIf ∀ (ids: List Nat) (id: Nat)
    (found: ∃ (i ∈ ids) => i = id):
    holds (given n => if n == 1 then True else ∃ (i ∈ given) => i = id) ids 0 :=
  found

theorem everyLast ∀ (ids: List Nat) (id: Nat)
    (found: ∀ (i ∈ ids) => i = id):
    holds
      (given n =>
        match n with
          | 1 => True
          | _ => ∀ (i ∈ given) => i = id)
      ids
      0 :=
  found
