-- A function's spec may be declared anywhere in its module: a caller
-- written above `firstOfSpec` still gets the fact about `firstOf`'s result,
-- since every declaration that names `firstOf` is checked after the spec
-- (docs/proposals/effectful-let-facts.md).

import Std (Fail, List, Option, Result, Effect)

def headOf (xs: List Nat) (first: Nat) [auto isHead: xs.head = Some first]: Nat := first

-- The fact `xs.head = Some first` comes from `firstOfSpec`, below.
def viaLaterSpec (xs: List Nat): {Fail} Nat :=
  let first := firstOf xs
  headOf xs first

--| The first of `xs`, or fail.
def firstOf (xs: List Nat): {Fail} Nat := xs.head.orFail "empty"

--| Every result of `firstOf xs` is the head of `xs`.
theorem firstOfSpec ∀ (xs: List Nat): Effect.Always (x => xs.head = Some x) (firstOf xs) :=
  Option.orFailSpec xs.head "empty"

def run (program: () → {Fail} Nat): Result Nat Text := Fail.toResult program

test "via a later spec" := run (() => viaLaterSpec [3, 4]) == Ok 3
