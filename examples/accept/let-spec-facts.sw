-- A `let` (or a statement line) that runs a call of a function with a spec,
-- a theorem `fSpec` saying what every result of `f` satisfies, gives the
-- lines below the fact about its result, unnamed, for `auto` and
-- `arithmetic` (docs/proposals/effectful-let-facts.md). Std's `orFail`s,
-- `need`, `ensure` and `toNatOrFail` have specs, and a program's own
-- function gets one the same way, by stating it.

import Std (Fail, List, Option, Result, Effect, Empty)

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

-- An argument that performs runs first, so the line is `bind (ask()) (a =>
-- call a)`: the fact bind goes around the call, inside the continuation, as
-- if the argument had its own `let`.
ability Ask where
  ask: () → {Ask} Option Nat

--| The number in `o` below ten, or fail.
def clamp (o: Option Nat): {Fail} Nat := match o with
  | Some x => x % 10
  | None => Fail.fail "none"

--| Every result of `clamp o` is below ten.
theorem clampSpec ∀ (o: Option Nat): Effect.Always (x => x < 10) (clamp o) := match o with
  | Some x =>
    let bound: x % 10 < 10 := arithmetic
    bound
  | None => y => Empty.impossible y

def small (n: Nat) [auto isSmall: n < 10]: Nat := n

def viaPerformingArgument: {Ask, Fail} Nat :=
  let x := clamp (ask())
  small x

-- Two performing arguments in a row, the second line's fact too.
def viaTwoArguments: {Ask, Fail} Nat :=
  let x := clamp (ask())
  let y := clamp (ask())
  small y

-- Nothing below uses the fact: the plain `bind` of a bind.
def unusedPerformingArgument: {Ask, Fail} Nat :=
  let x := clamp (ask())
  x + 1

def withAnswer (answer: Option Nat) (program: () → {Ask, Fail} Nat): {Fail} Nat :=
  handle program() with
    | return x => x
    | ask(), k => k answer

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
test "performing argument" := run (() => withAnswer (Some 37) (() => viaPerformingArgument)) == Ok 7
test "performing argument fails" := run (() => withAnswer None (() => viaPerformingArgument)) == Err "none"
test "two arguments" := run (() => withAnswer (Some 25) (() => viaTwoArguments)) == Ok 5
test "unused argument" := run (() => withAnswer (Some 12) (() => unusedPerformingArgument)) == Ok 3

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
