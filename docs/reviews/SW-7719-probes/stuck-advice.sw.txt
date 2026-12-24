import Std (List, Nat, Bool)
def c1 (xs: List Nat) (i x: Nat): Nat := if h: i < xs.length && xs.getLt i == x then 1 else 0
def c2 (xs: List Nat) (i x: Nat): Nat := if h: i >= xs.length || xs.getLt i == x then 1 else 0
def c3 (xs: List Nat) (i x: Nat): Bool := !(i < xs.length) || xs.getLt i == x
def c4 (xs: List Nat) (i j x: Nat): Nat := if h: i < xs.length && j < i && xs.getLt j == x then 1 else 0
theorem c5 ∀ (xs: List Nat) (i x: Nat): i < xs.length ∧ xs.getLt i = x → True := (h => True.intro)
def c6 (xs: List Nat) (i j x: Nat): Nat := if h: x < 3 || i >= xs.length || xs.getLt i == x then 1 else 0
def c7 (xs: List Nat) (i x: Nat): Bool := !(i >= xs.length) && xs.getLt i == x
def c8 (xs: List Nat) (i x: Nat): Bool := !(xs.isEmpty) && xs.getLt 0 == x
theorem c9 ∀ (xs: List Nat) (i x: Nat): i ≥ xs.length ∨ xs.getLt i = x := ?
def c10 (xs: List Nat) (i x: Nat): Nat := if h: (i < xs.length ∧ x < 3) && xs.getLt i == x then 1 else 0
