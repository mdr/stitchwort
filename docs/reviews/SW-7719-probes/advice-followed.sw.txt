import Std (List, Nat, Bool)
-- s1's two ways
def c1a (xs: List Nat) (i x: Nat): Nat := if i < xs.length && xs.getLt i == x then 1 else 0
def c1b (xs: List Nat) (i x: Nat): Nat := if h: i < xs.length then (if k: xs.getLt i == x then 1 else 0) else 0
-- s2's two ways, as printed
def c2a (xs: List Nat) (i x: Nat): Nat := if xs.length ≤ i || xs.getLt i == x then 1 else 0
def c2b (xs: List Nat) (i x: Nat): Nat := if h: xs.length ≤ i then 1 else if k: xs.getLt i == x then 1 else 0
-- s3, s7: the opposite test
def c3a (xs: List Nat) (i x: Nat): Bool := i >= xs.length || xs.getLt i == x
def c7a (xs: List Nat) (i x: Nat): Bool := i < xs.length && xs.getLt i == x
-- s4 without the name
def c4a (xs: List Nat) (i j x: Nat): Nat := if i < xs.length && j < i && xs.getLt j == x then 1 else 0
-- s5's two ways
theorem c5a ∀ (xs: List Nat) (i x: Nat) (h: i < xs.length) (k: xs.getLt i = x): True := byComputing
theorem c5b ∀ (xs: List Nat) (i x: Nat): i < xs.length → xs.getLt i = x → True := (h k => byComputing)
-- s6: as printed, and in full
def c6a (xs: List Nat) (i j x: Nat): Nat := if x < 3 || xs.length ≤ i || xs.getLt i == x then 1 else 0
def c6b (xs: List Nat) (i j x: Nat): Nat := if g: x < 3 then 1 else if h: xs.length ≤ i then 1 else if k: xs.getLt i == x then 1 else 0
-- c10 as printed
def c10a (xs: List Nat) (i x: Nat): Nat := if i < xs.length ∧ x < 3 && xs.getLt i == x then 1 else 0
def c10b (xs: List Nat) (i x: Nat): Nat := if h: i < xs.length ∧ x < 3 then (if k: xs.getLt i == x then 1 else 0) else 0
def d6a (xs: List Nat) (i x: Nat): Nat := if i < xs.length && (x < 3 || xs.getLt i == x) then 1 else 0
def d7a (xs: List Nat) (i x: Nat): Nat := if i < xs.length && x < 3 && xs.getLt i == x then 1 else 0
