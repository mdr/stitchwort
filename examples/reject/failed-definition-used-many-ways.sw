-- expect-error: E-DECREASING
-- A definition whose measure is refused computes to nothing. What uses it waits
-- for it, whatever the use asks of it, and has no error of its own: not that
-- `rewrite repeatedly` has no rule in it, nor that a value of a type it gives has
-- no such method or field (SW-9458).
import Std (Nat)

def Shape (n: Nat): Type
    decreasing n
:=
  if n == 0 then Nat else Shape (n - 0)

def size (x: Shape 0): Nat := x.length

def first (x: Shape 0): Nat := x.fst

def width (x: Shape 0): Nat :=
  let { left, right } := x
  1

def height (x: Shape 0): Nat := match x with | { left, right } => 1

theorem rewritten ∀ (x: Shape 0): Shape 0 = Shape 0 := rewrite repeatedly [Shape]
