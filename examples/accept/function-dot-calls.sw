-- A dot call on a function looks the name up in `Function` (D3859), as one
-- on an equation looks in `Eq`: `distanceTo.uncurry` is
-- `Function.uncurry distanceTo`, and `g.compose f` is `g ∘ f`, `g` after `f`
-- (D3861). Any function type has the namespace: dependent ones and ones that
-- perform abilities too. A record field holding a function is still the
-- record's field: `ops.step 3` applies it.

import Std (Fail, List)

def distanceTo (from to: Nat): Nat := if from ≤ to then to - from else from - to

def walked (stops: List Nat): Nat := [0, ..stops].zipWithNext.sumBy distanceTo.uncurry

test "walked" := walked [3, 1, 4] == 8

def double (n: Nat): Nat := 2 * n

def increment (n: Nat): Nat := n + 1

def doubleThenIncrement: Nat → Nat := increment.compose double

test "compose" := doubleThenIncrement 5 == 11

def product (a b: Nat): Nat := a * b

def sums (pairs: List (Nat, Nat)): List Nat := [distanceTo, product].map .uncurry |> .flatMap (f => pairs.map f)

test "sections" := sums [(2, 3)] == [1, 6]

def check (limit n: Nat): {Fail} Nat := if n ≤ limit then n else Fail.fail "over the limit"

def checkAll (pairs: List (Nat, Nat)): {Fail} List Nat := pairs.map check.uncurry

type Ops = { step: Nat → Nat, name: Text }

def ops: Ops := { step = double, name = "double" }

test "record field" := ops.step 3 == 6 ∧ (ops.step.compose increment) 3 == 8

test "effectful" :=
  Fail.toResult (() => checkAll [(5, 3)]) == Ok [3] ∧ Fail.toResult (() => checkAll [(2, 3)]) == Err "over the limit"
