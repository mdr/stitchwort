-- `decreasing` in a function polymorphic in its effect row: recursive calls
-- in sequence, each inside the continuation of the one before. In a row
-- `{e}` that continuation is passed to `Effect.bindDv` (or, where `e` can't
-- be partial, `Effect.bindIn`), whose congruence `decreasing` builds
-- itself, since it can't be stated in source.
import Std (Fail, Nat, Option)
import Std.Effect (Effects)

-- Two recursive calls one after the other, and a call of `g`, whose
-- abilities are the caller's.
def total (n: Nat) (g: Nat → {e} Nat): {e} Nat
    decreasing n
:=
  match n with
    | Zero => g 0
    | Succ m =>
      let a := total m g
      let b := total m g
      a + b

-- A row stored in data has no divergence index: `e` is total here, and the
-- steps are passed to `Effect.bindIn`.
type Step (e: Effects) = { run: Nat → {e} Nat }

def repeat (n: Nat) (step: Step e): {e} Nat
    decreasing n
:=
  match n with
    | Zero => step.run 0
    | Succ m =>
      let a := repeat m step
      let b := repeat m step
      a + b

def checked (limit x: Nat): {Fail} Nat := if x < limit then x + 1 else Fail.fail "too big"

test "pure: the row is empty" := total 3 (x => x + 1) == 8

test "with Fail: within the limit" := Fail.toOption (() => total 2 (checked 5)) == Some 4

test "with Fail: over the limit" := Fail.toOption (() => total 2 (checked 0)) == None

test "a stored row, pure" := repeat 3 { run = x => x + 1 } == 8

test "a stored row, with Fail" := Fail.toOption (() => repeat 2 { run = checked 5 }) == Some 4
