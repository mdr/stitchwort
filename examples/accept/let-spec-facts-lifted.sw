-- A `let` of a call with a spec hands its fact on wherever the call runs:
-- a `{Fail}` call inside an `{IO, Fail}` definition (moved there by
-- `translate`), inside a `{Fail | e}` one (by `widenIn`), and inside one
-- that may not finish, `{Fail, Partial}` (docs/proposals/effectful-let-facts.md).

import Std (Fail, IO, List, Option)

def headOf (xs: List Nat) (first: Nat) [auto isHead: xs.head = Some first]: Nat := first

-- More abilities than the call's.
def withIo (xs: List Nat): {IO, Fail} Nat :=
  let first := xs.head.orFail "empty"
  IO.print "first: ${first}"
  headOf xs first

-- A row variable after the call's abilities.
def anyRow (xs: List Nat): {Fail | e} Nat :=
  let first := xs.head.orFail "empty"
  headOf xs first

-- A callback's row after the call's abilities.
def withCallback (xs: List Nat) (f: Nat → {e} Nat): {Fail | e} Nat :=
  let first := xs.head.orFail "empty"
  let n := f (headOf xs first)
  n

-- A definition that may not finish.
def partial (xs: List Nat): {Fail, Partial} Nat :=
  let first := xs.head.orFail "empty"
  headOf xs first

-- Nothing below uses the fact: the plain `bind` of the moved call.
def unusedWithIo (xs: List Nat): {IO, Fail} Nat :=
  let first := xs.head.orFail "empty"
  first + 1

def run (program: () → {Fail} Nat): Result Nat Text := Fail.toResult program

def runPartial (program: () → {Fail, Partial} Nat): {Partial} Result Nat Text := Fail.toResult program

test "any row" := run (() => anyRow [3, 4]) == Ok 3
test "any row fails" := run (() => anyRow []) == Err "empty"
test "callback" := run (() => withCallback [2] (n => n + 1)) == Ok 3

def main (): {IO, Fail, Partial} () :=
  let viaIo := withIo [5]
  let open := anyRow [6]
  let callback := withCallback [7] (n => n * 2)
  let finished := partial [8]
  let unused := unusedWithIo [9]
  let caught := runPartial (() => partial [])
  IO.print "${[viaIo, open, callback, finished, unused]} ${caught}"
