-- With a variable in scope whose type has no values (`Empty`, `Void`),
-- `cases` proves any proposition, wherever it stands in a proof: a part of a
-- conjunction, an argument, a record's proof field, a type. Its proof is a
-- call of a helper, not a bare `case`, which stands only at the top of a
-- definition (SW-7740). A case that a hypothesis closes keeps that proof,
-- as `both` and `facts` did before.
import Std (Empty)

theorem both ∀ (e: Empty) (n: Nat) (h: n = 5): n = 5 ∧ n = 5 := Both cases cases

theorem flipped ∀ (e: Empty) (n: Nat) (h: n = 5): 5 = n := (cases: n = 5).flipped

theorem facts ∀ (e: Empty) (n: Nat) (h: n = 5) (k: n = 5 → n < 9): n = 5 ∧ n < 9 := byFacts

theorem void ∀ (v: Void) (n: Nat) (h: n = 5): n = 5 ∧ n = 5 := Both cases cases

type Sized = { size: Nat, small: size < 3 }

theorem sameSized ∀ (e: Empty) (n: Nat)
    (h: n < 3):
    ({ size = n, small = cases }: Sized) = { size = n, small = cases } :=
  byComputing

theorem anything ∀ (e: Empty): 1 = 2 := cases

theorem anythingFromVoid ∀ (v: Void): 1 = 2 := cases

theorem bothImpossible ∀ (e: Empty): 1 = 2 ∧ 3 = 4 := Both cases cases

theorem impossibleFlipped ∀ (e: Empty): 2 = 1 := (cases: 1 = 2).flipped

theorem inType ∀ (e: Empty) (h: (cases: 1 = 2) = (cases: 1 = 2)): 1 = 1 := byComputing

def oversized (e: Empty): Sized := { size = 9, small = cases }

def pick (b: Bool) (e: Empty): Sized := if b then { size = 9, small = cases } else { size = 1, small = byComputing }
