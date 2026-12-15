-- `auto` proves a conjunction from its sides, each found the same way, and an
-- equation of pairs or records from their parts' equations: with both
-- `match`es' equations in scope, `xs.head = Some a ∧ ys.head = Some b` and
-- `(xs.head, ys.head) = (Some a, Some b)` follow.

import Std (Nat, List, Option, auto)

def both (xs ys: List Nat) (a b: Nat) [auto h: xs.head = Some a ∧ ys.head = Some b]: Nat := a + b

def sumHeads (xs ys: List Nat): Nat := match xs.head with
  | Some a =>
    match ys.head with
      | Some b => both xs ys a b
      | None => 0
  | None => 0

test "sum of heads" := sumHeads [1, 2] [3] == 4 ∧ sumHeads [] [3] == 0

def pairOf (xs ys: List Nat) (a b: Nat) [auto h: (xs.head, ys.head) = (Some a, Some b)]: Nat := a * b

def productOfHeads (xs ys: List Nat): Nat := match xs.head with
  | Some a =>
    match ys.head with
      | Some b => pairOf xs ys a b
      | None => 0
  | None => 0

test "product of heads" := productOfHeads [2] [5, 1] == 10

-- A record equation, one field already the same on both sides.
type Spot = { row: Option Nat, column: Nat }

def at (xs: List Nat) (row column: Nat) [auto h: ({ row = xs.head, column }: Spot) = { row = Some row, column }]: Nat :=
  row + column

def spotOf (xs: List Nat) (column: Nat): Nat := match xs.head with
  | Some row => at xs row column
  | None => 0

test "spot" := spotOf [4] 1 == 5

-- An omitted proof field whose type is a conjunction.
type Both = { x: Nat, y: Nat, ok: x ≠ 0 ∧ y ≠ 0 }

def make (x y: Nat) (hx: x ≠ 0) (hy: y ≠ 0): Both := { x, y }

-- The term `auto`, with a nested conjunction.
def nested (x y z: Nat) (hx: x ≠ 0) (hy: y ≠ 0) (hz: 0 < z): x ≠ 0 ∧ (y ≠ 0 ∧ z ≠ 0) := auto
