-- expect-warning: L-COMPREHENSION
-- A `flatMap` whose lambda's body is a `map`, `flatMap` or `filterMap` over a
-- lambda is a list comprehension, `[for p in xs, q in ys, if c => e]`: the
-- lint `comprehension` (a hint) says so, and its fix writes it, the same
-- term. A guard written as `if c then Some e else None` is `if c`, and a
-- `match some` is `some p in xs`. A single `map` is left alone.
import Std (List, Nat, Option)

def grid (height width: Nat): List (Nat, Nat) :=
  List.range 0 height |> .flatMap (row => List.range 0 width |> .map (column => (row, column)))

def cube (range: List Nat): List (List Nat) := range.flatMap (x => range.flatMap (y => range.map (z => [x, y, z])))

def pairs (numbers: List Nat): List (Nat, Nat) :=
  numbers.flatMap (a => numbers.filterMap (b => if a < b then Some (a, b) else None))

def ordered (numbers: List (Nat, Nat)): List (Nat, Nat) :=
  numbers.flatMap (((i, x)) => numbers.filterMap (match some | (j, y) if i != j => (x, y)))

def doubled (numbers: List Nat): List Nat := numbers.map (n => n * 2)
