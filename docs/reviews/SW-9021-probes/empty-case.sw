namespace Probe

import Std (Nat, List)

type Never: Type

-- For all over an empty type.
theorem anything ∀ (x: Never): 1 = 2 := match x with | ()

-- An `if` in a statement whose interesting branch needs `n < 0`.
theorem guarded ∀ (n: Nat): if n < 0 then n * n = 7 else True := byComputing

-- "Every item of the result is small": true of a function that returns nothing.
def smallOnes (xs: List Nat): List Nat := []

theorem smallOnesSmall ∀ (xs: List Nat): ∀ (x ∈ smallOnes xs) => x < 10 := x mem => match mem with | ()

-- Shadowing by a binder: reads "n is at most the limit".
def limit: Nat := 100

theorem underLimit ∀ (n: Nat): ∃ (limit: Nat) => n ≤ limit := Witness n arithmetic
