-- expect-warning: L-UNUSED-ABILITY
-- A function's row says what its body may do: `def f (n: Nat): {Fail} Nat`
-- may fail. When nothing in the body performs an ability the row names, the
-- row promises more than the function does, and the lint `unused-ability` (a
-- hint) says which ability to drop. The quick fix removes it, and the row's
-- braces when it is the last one.
import Std (List, Text, Fail, Empty, IO, Bool)

ability Log where
  say: Nat → {Log} ()

-- Fires: the body is a pure expression.
def pure (n: Nat): {Fail} Nat := n + 1

-- Fires: two abilities and neither is performed.
def twoUnused (n: Nat): {Fail, Log} Nat := n

-- Fires on `Fail` only: `Log` is performed.
def oneUsed (n: Nat): {Fail, Log} Nat :=
  Log.say n
  n

-- Fires on `Fail`: `Partial` is a mode, not an ability, so it is never named.
def partial (n: Nat): {Fail, Partial} Nat := n

-- Fires: the body calls pure functions only.
def callsPure (xs: List Nat) (t: Text): {Fail} Nat := xs.length + t.length

-- Not: the body fails.
def fails (n: Nat): {Fail} Nat := if n == 0 then Fail.fail "zero" else n

-- Not: the body calls a function that fails (`Fail.need`'s row is `{Fail}`).
def viaCall (t: Text): {Fail} Nat := Text.toNatOrFail t

-- Not: a dot call with no written arguments, which is a call all the same.
def viaDot (t: Text): {Fail} Nat := t.toNatOrFail

-- Not: the same in a `let`.
def viaDotInLet (t: Text): {Fail} Nat :=
  let n := t.toNatOrFail
  n + 1

-- Not: a pipe into a method section, which fills the receiver in (`t |> .f`
-- is `t.f`), so it is the call above.
def viaPipeDot (t: Text): {Fail} Nat := t |> .toNatOrFail

-- Not: a definition of computation type named on its own is run there.
def failing: {Fail} Nat := Fail.fail "no"

def viaConstant: {Fail} Nat := failing

-- Not: an operation's name on its own is a function value, not a call.
def viaOp: Text → {Fail} Empty := Fail.stop

-- Not: a record's field, called on its own (`task.run` is `task.run ()`).
type Task: Type = { run: () → {Fail} Nat }

def viaField (task: Task): {Fail} Nat := task.run ()

-- Not: the body calls a parameter whose type has the ability.
def viaParam (f: Nat → {Fail} Nat) (n: Nat): {Fail} Nat := f n

-- Not: the row ends in a variable, so it stands for the caller's abilities.
def openRow (f: () → {e} Nat): {Fail | e} Nat := f ()

-- Not: a handler's row comes from its clauses.
def handled (prog: () → {Fail | e} a): {Fail | e} a :=
  handle prog() with
    | return x => x
    | Fail.stop msg, _ => Fail.fail msg

-- Not: `List.map`'s own row is the callback's (`{e}`), and this callback
-- fails.
def mapped (xs: List Nat) (f: Nat → {Fail} Nat): {Fail} List Nat := List.map xs f

-- Not: the pipe's left side performs `Fail`. A pipe fills a method section's
-- receiver in (`x |> .f a` is `x.f a`), and the receiver runs before the
-- call, as an argument does (SW-5649).
type Grid: Type = { cells: List Nat }

def Grid.positionsWhere (grid: Grid) (keep: Nat → Bool): List Nat := grid.cells.filter keep

def parseGrid (t: Text): {Fail} Grid := Fail.fail t

def viaPipeMethod (t: Text): {Fail} List Nat := parseGrid t |> .positionsWhere (== 1)

-- Not: the same call without a pipe, a dot call on a call's result.
def viaDotOnCall (t: Text): {Fail} List Nat := (parseGrid t).positionsWhere (== 1)

-- Not: a call with named arguments of a function that fails, after a name
-- bound by a `let` (SW-6063).
def searching (grid: Grid) (known: List Nat): (rounds: Nat) -> {Fail} List Nat
  | Zero => Fail.fail "no"
  | Succ _ => known

def viaNamedAfterLet (grid: Grid): {Fail} Nat :=
  let start := [0]
  searching grid (known := start) (rounds := 3) |> .length

-- Fires: `List.map`'s row is its callback's, and this callback performs
-- nothing, so the call doesn't either.
def mapsPure (xs: List Nat): {Fail} List Nat := xs.map (x => x + 1)

-- Fires on `Log`: the `Fail` the callback performs is handled by
-- `Fail.toOption`, whose own row is what is left, here nothing.
def failureHandled (n: Nat): {Log} Option Nat := Fail.toOption (() => if n == 0 then Fail.fail "zero" else n)

-- Not: what a handled computation performs besides the handled ability
-- passes on to the handler's row.
def logsInHandled (n: Nat): {Log} Nat :=
  handle (Log.say n; Fail.fail "x") with
    | return x => x
    | Fail.stop _, _ => 0

-- Not: a recursive partial definition, whose body the checker reads with a
-- recursion label of its own beside `Fail`.
def countdown (n: Nat): {Fail, Partial} Nat := if n == 0 then Fail.fail "zero" else countdown (n - 1)

-- Not: a function given as it is, whose row has the ability: the
-- composition fails where `parseGrid` does.
def cellsParsed: Text → {Fail} List Nat := .cells ∘ parseGrid

-- Fires: the `Fail` performed is the returned function's, in its own row; it
-- runs where that function is called, not here.
def returnsFailing (n: Nat): {Fail} (Nat → {Fail} Nat) := x => Fail.fail "no"

-- Not: this one fails before it returns the function, too.
def failsFirst (n: Nat): {Fail} (Nat → {Fail} Nat) := if n == 0 then Fail.fail "zero" else x => Fail.fail "no"

-- Not: a function that only runs what it is given, whose row is wider so that
-- a law's two sides have the same one (`Effect.passesInto`).
def withLog (c: () → {Fail} Nat) (): {Fail, Log} Nat := c ()

def stepWithLog (step: Nat → Nat → {Fail} Nat) (state n: Nat): {Fail, Log} Nat := step state n

-- Fires on `Log`: this one does something of its own to what it runs.
def nextWithLog (c: () → {Fail} Nat) (): {Fail, Log} Nat := c () + 1

-- Fires: what it is given performs nothing, so there is no row to widen.
def runsPure (f: Nat → Nat) (n: Nat): {Fail} Nat := f n

-- Not: `main`'s row is the runner's, so the lint leaves it alone.
def main(): {Fail, IO} () := IO.print "unused-ability"

test "the pure rows still give their values" :=
  Fail.toOption (() => pure 1) == Some 2
    && Fail.toOption (() => partial 5) == Some 5
    && Fail.toOption (() => callsPure [1, 2] "abc") == Some 5
    && Fail.toOption (() => viaDot "12") == Some 12
    && Fail.toOption (() => viaDotInLet "12") == Some 13
    && Fail.toOption (() => viaPipeDot "12") == Some 12
    && Fail.toOption (() => viaField { run = () => 7 }) == Some 7
