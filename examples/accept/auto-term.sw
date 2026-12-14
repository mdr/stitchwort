-- `auto` is a proof term: whatever an `[auto]` parameter would be given (a
-- fact in scope, a check that can be run, or a short step from the facts),
-- written where a proof goes. It sits beside the `[auto h: P]` binder.

import Std (Nat, auto)

type Space = { width: Nat, widthPositive: 0 < width }

def need (n: Nat) (positive: 0 < n): Nat := n

-- As an argument.
def asArgument (n: Nat) (positive: 0 < n): Nat := need n auto

-- In a `let`.
def inLet (n: Nat) (bounded: 0 < n ∧ n < 9): Nat :=
  let positive: 0 < n := auto
  need n positive

-- As a record's proof field.
def space (width: Nat) (positive: 0 < width): Space := { width, widthPositive = auto }

-- With an ascription saying which fact is meant.
def ascribed (n: Nat) (positive: 0 < n): Nat := need n (auto: 0 < n)

-- A closed statement, found by running a check.
def closed: Nat := need 3 auto

-- The binder still declares an `[auto]` parameter.
def withBinder (n: Nat) [auto positive: 0 < n]: Nat := need n auto

test "auto" := asArgument 3 byComputing == 3
test "space" := (space 2 byComputing).width == 2
test "closed" := closed == 3
