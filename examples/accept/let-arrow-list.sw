-- `let p <- e` on a `List` (D4029, SW-6446): a list is read through its
-- `Monad` instance as any type with one is, and the instance's `flatMap` is
-- `List.flatMap`, so the block is `List.flatMap xs (x => rest)`, the rest
-- run once for each element and the lists it gives joined. The last line is
-- a list. The rest is checked against `List.flatMap`'s own type, whose
-- callback may perform an ability, so it may perform what the block may.
-- The hint `arrow-list` points each block to the comprehension that says it
-- directly (`examples/accept/lint-arrow-list.sw`).
import Std (List, Fail)

def pairs (xs ys: List Nat): List (Nat, Nat) :=
  let x <- xs
  let y <- ys
  if x < y then [(x, y)] else []

test "pairs" := pairs [1, 2] [2, 3] == [(1, 2), (1, 3), (2, 3)]

-- The term is the nest of `List.flatMap`s, with the same hash as if
-- written by hand.
theorem pairsIsFlatMap ∀ (xs ys: List Nat):
    pairs xs ys = List.flatMap xs (x => List.flatMap ys (y => if x < y then [(x, y)] else [])) :=
  byComputing

def doubled (xs: List Nat): List Nat :=
  let x <- xs
  [x * 2]

test "doubled" := doubled [1, 2, 3] == [2, 4, 6]

-- An effectful rest: a zero fails the whole block.
def positive (xs: List Nat): {Fail} List Nat :=
  let x <- xs
  if x == 0 then Fail.fail "zero" else [x, x]

test "positive" := Fail.toResult (() => positive [1, 2]) == Ok [1, 1, 2, 2]
test "positive, a zero fails" := Fail.toResult (() => positive [1, 0]) == Err "zero"
