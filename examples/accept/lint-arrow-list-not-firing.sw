-- The hint `arrow-list` is for a block that reads a `List` with `<-`:
-- none of these is one. An `Option` and a `Result` block, a comprehension,
-- a `flatMap` written out, and a list block with an `@[allow]`.
import Std (List)

def both (a b: Option Nat): Option Nat :=
  let x <- a
  let y <- b
  Some (x + y)

def checked (a: Result Nat Text): Result Nat Text :=
  let x <- a
  if x == 0 then Err "zero" else Ok x

def pairs (xs ys: List Nat): List (Nat, Nat) := [for x in xs, y in ys, if x < y => (x, y)]

def spread (xs: List Nat): List Nat := xs.flatMap (x => [x, x])

@[allow "arrow-list"]
def doubled (xs: List Nat): List Nat :=
  let x <- xs
  [x * 2]
