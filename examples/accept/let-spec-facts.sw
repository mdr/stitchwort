-- A `let` (or a statement line) that runs a call of a function with a spec,
-- a theorem `fSpec` saying what every result of `f` satisfies, gives the
-- lines below the fact about its result, unnamed, for `auto` and
-- `arithmetic` (docs/proposals/effectful-let-facts.md). Std's `orFail`s,
-- `need`, `ensure` and `toNatOrFail` have specs, and a program's own
-- function gets one the same way, by stating it.

import Std (Fail, List, Option, Result, Effect)

def headOf (xs: List Nat) (first: Nat) [auto isHead: xs.head = Some first]: Nat := first

def okOf (result: Result Nat Text) (n: Nat) [auto isOk: result = Ok n]: Nat := n

def nonZero (n: Nat) [auto checked: (n != 0) = True]: Nat := n

-- A pipe into `.orFail`: the fact is `found = Some first`.
def viaPipe (xs: List Nat): {Fail} Nat :=
  let found := xs.head
  let first := found |> .orFail "empty"
  headOf xs first

-- A dot call.
def viaDot (xs: List Nat): {Fail} Nat :=
  let first := xs.head.orFail "empty"
  headOf xs first

def viaResult (result: Result Nat Text): {Fail} Nat :=
  let n := result.orFail
  okOf result n

-- A statement line: `ensure`'s fact is that the check passed.
def viaEnsure (n: Nat): {Fail} Nat :=
  Fail.ensure (n != 0) "zero"
  nonZero n

-- `arithmetic` reads the fact too.
def viaArithmetic (n: Nat): {Fail} Nat :=
  Fail.ensure (n < 10) "too big"
  let small: n + 1 <= 10 := arithmetic
  n

def parsedOf (text: Text) (n: Nat) [auto parsed: text.trim.toNat = Some n]: Nat := n

def viaToNat (text: Text): {Fail} Nat :=
  let n := text.toNatOrFail
  parsedOf text n

--| The first of `xs`, or fail.
def firstOf (xs: List Nat): {Fail} Nat := xs.head.orFail "empty"

--| Every result of `firstOf xs` is the head of `xs`.
theorem firstOfSpec ∀ (xs: List Nat): Effect.Always (x => xs.head = Some x) (firstOf xs) :=
  Option.orFailSpec xs.head "empty"

-- A program's own function with a spec.
def viaOwnSpec (xs: List Nat): {Fail} Nat :=
  let first := firstOf xs
  headOf xs first

-- Nothing below uses the fact: the same term as a `let` of a call without a
-- spec, a plain `bind`.
def unused (xs: List Nat): {Fail} Nat :=
  let first := xs.head.orFail "empty"
  first + 1

def run (program: () → {Fail} Nat): Result Nat Text := Fail.toResult program

test "pipe" := run (() => viaPipe [3, 4]) == Ok 3
test "pipe fails" := run (() => viaPipe []) == Err "empty"
test "dot" := run (() => viaDot [5]) == Ok 5
test "result" := run (() => viaResult (Ok 7)) == Ok 7
test "result fails" := run (() => viaResult (Err "no")) == Err "no"
test "ensure" := run (() => viaEnsure 8) == Ok 8
test "ensure fails" := run (() => viaEnsure 0) == Err "zero"
test "arithmetic" := run (() => viaArithmetic 4) == Ok 4
test "arithmetic fails" := run (() => viaArithmetic 12) == Err "too big"
test "to nat" := run (() => viaToNat " 12 ") == Ok 12
test "own spec" := run (() => viaOwnSpec [9, 1]) == Ok 9
test "unused" := run (() => unused [6]) == Ok 7

def main (): {IO, Fail} () :=
  let results := [
    viaPipe [3, 4],
    viaDot [5],
    viaResult (Ok 7),
    viaEnsure 8,
    viaArithmetic 4,
    viaToNat "12",
    viaOwnSpec [9],
    unused [6]
  ]
  IO.print "${results}"
