-- expect-error: E-UNKNOWN-FIELD
-- A `let` that takes a wrong value apart: the mistakes in the lines below it are told too (SW-8949). A name has a type there where that part of a tuple written out is right.
import Std (Fail, List, Nat, Text)

ability Ask where
  ask: () → {Ask} Nat

-- Nothing says what types `a` and `b` have, so their uses say nothing.
def unknownTypes (n: Nat): Nat :=
  let (a, b) := n.nope
  let sum := n + "a"
  a.size + b

-- Of the parts only the second is wrong.
def partsWritten (n: Nat) (xs: List Nat): Nat :=
  let (m, (few, other)) := (n, (xs.take "a", xs))
  let size := other.nope
  m + "b" + few.length

def performing (n: Nat): {Ask} Nat :=
  let (a, b) := (Ask.ask (), n.nope)
  let c := Ask.ask () + "c"
  n + "d"

def orElse (n: Nat): Nat :=
  let Some k := n.nope else n + "e"
  k + (n + "f")

-- In a proof, only what is wrong whatever the value.
theorem proved ∀ (n: Nat): 0 ≤ n :=
  let (low, high) := nothing n
  let other: n = 3 := byComputing
  nowhere low

-- In a proof, only a name that nothing declares is told.
theorem alsoProved ∀ (n: Nat): n = n :=
  let (low, high) := n.nope
  let other: Nat := nowhere
  let sum := n + "f"
  byComputing
