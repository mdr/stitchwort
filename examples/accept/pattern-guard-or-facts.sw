-- The arms below a guard `p || q` know that neither holds, as the `else` of
-- `if p || q` does, for `arithmetic` written there and for an `auto` argument
-- (SW-7816). A guard whose arms need no such fact keeps its plain test.
import Std (List, Nat, Option)

def gap (from to: Nat) (below: from < to): Nat := to - from

def left (limit skip: Nat): Nat → Nat
  | n if n >= limit || skip == 3 => 0
  | n => gap n limit arithmetic

test "left" := left 10 0 4 == 6 ∧ left 10 0 12 == 0 ∧ left 10 3 4 == 0

def item (xs: List Nat) (skip: Nat) (at: Option Nat): Nat := match at with
  | Some i if i >= xs.length || i == skip => 0
  | Some i => xs.getLt i
  | None => 1

test "item" := item [5, 6, 7] 0 (Some 2) == 7 ∧ item [5, 6, 7] 2 (Some 2) == 0 ∧ item [5] 0 (Some 1) == 0

-- Two such guards, the second's arms needing what the first says.
def between (low high skip: Nat): Nat → Nat
  | n if n >= high || skip == 1 => 0
  | n if low >= n || skip == 2 => 1
  | n => gap low n arithmetic + gap n high arithmetic

test "between" := between 2 10 0 5 == 8 ∧ between 2 10 0 2 == 1 ∧ between 2 10 0 11 == 0
