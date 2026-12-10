-- expect-warning: L-ARROW-LIST
-- A block reading a `List` with `let p <- xs` is usually clearer as a list
-- comprehension: the hint `arrow-list` shows the one that says the same,
-- once for the whole block. Each arrow is a generator, an `if c then … else
-- []` around the last line a guard, and a last line `[e]` the result; any
-- other last line is a spread result, `=> ..e`. It has no fix: the arrows
-- are nested `List.flatMap`s and the comprehension ends in a `List.map` or
-- `List.filterMap`, equal by `List.mapIsFlatMap` but not the same term.
import Std (List)

def pairs (xs ys: List Nat): List (Nat, Nat) :=
  let x <- xs
  let y <- ys
  if x < y then [(x, y)] else []

def doubled (xs: List Nat): List Nat :=
  let x <- xs
  [x * 2]

def repeated (xs: List Nat): List Nat :=
  let x <- xs
  let n := x + 1
  List.replicate n x
