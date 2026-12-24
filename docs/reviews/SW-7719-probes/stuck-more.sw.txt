import Std (List, Nat, Bool)
-- more stuck cases: what does each say?
def useH (xs: List Nat) (i x: Nat) (h: i < xs.length ∧ xs.getLt i = x): Nat := 1
-- inside an if's branch, in a let, a match guard
def d1 (xs: List Nat) (i x: Nat): Nat := if x < 9 then (if h: i < xs.length && xs.getLt i == x then 1 else 0) else 2
def d2 (xs: List Nat) (i x: Nat): Bool :=
  let ok := !(i < xs.length) || xs.getLt i == x
  ok
-- the left would NOT settle it: generic advice expected
def d3 (xs: List Nat) (i x: Nat): Nat := if h: x < xs.length && xs.getLt i == x then 1 else 0
-- statement inside a type of a parameter and in a result
def d4 (xs: List Nat) (i x: Nat) (h: i < xs.length ∧ xs.getLt i = x): Nat := 1
-- a Bool on the left
def d5 (xs: List Nat) (i x: Nat): Nat := if h: xs.isEmpty == False && xs.getLt 0 == x then 1 else 0
-- nested in brackets on the right
def d6 (xs: List Nat) (i x: Nat): Nat := if h: i < xs.length && (x < 3 || xs.getLt i == x) then 1 else 0
-- three sides, the first settles the third
def d7 (xs: List Nat) (i x: Nat): Nat := if h: i < xs.length && x < 3 && xs.getLt i == x then 1 else 0
