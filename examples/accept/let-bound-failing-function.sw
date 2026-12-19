-- A `let` bound to a function that can `Fail`, called inside a block that is
-- itself the value of another `let`: the call is a failing step, so the
-- outer `let` runs it, though nothing before the block names `Fail`.
import Std.Fail (fail, toResult)
import Std (Fail, Result)

def previous (n: Nat): {Fail} Nat := if n == 0 then fail "zero" else n - 1

def stepBack (m: Nat): {Fail} Nat :=
  let total := (let step := previous; let start := m + 1; step start)
  total

-- The innermost binding of a name decides: here `step` is a plain function.
def shadowed (m: Nat): {Fail} Nat :=
  let step := previous
  let total := (let step := (n: Nat) => n + 1; let start := m + 1; step start)
  total

test "steps back" := toResult (() => stepBack 4) == Ok 4
test "shadowed" := toResult (() => shadowed 4) == Ok 6

def twice (a b: Nat): {Fail} Nat := if a == 0 then fail "zero" else a + b

-- A name bound to a lambda that performs, or to an effectful function
-- missing an argument, is judged by that value when called.
def lambdaStep (m: Nat): {Fail} Nat :=
  let total := (let step := (n: Nat) => previous n; let start := m + 1; step start)
  total

def partialStep (m: Nat): {Fail} Nat :=
  let total := (let step := twice 1; let start := m + 1; step start)
  total

test "lambda" := toResult (() => lambdaStep 4) == Ok 4
test "partial application" := toResult (() => partialStep 4) == Ok 6
