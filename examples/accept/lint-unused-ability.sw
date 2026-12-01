-- expect-warning: L-UNUSED-ABILITY
-- A function's row says what its body may do: `def f (n: Nat): {Fail} Nat`
-- may fail. When nothing in the body performs an ability the row names, the
-- row promises more than the function does, and the lint `unused-ability` (a
-- hint) says which ability to drop. The quick fix removes it, and the row's
-- braces when it is the last one.
import Std (List, Text, Fail, IO)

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

-- Not: the body calls a parameter whose type has the ability.
def viaParam (f: Nat → {Fail} Nat) (n: Nat): {Fail} Nat := f n

-- Not: the row ends in a variable, so it stands for the caller's abilities.
def openRow (f: () → {e} Nat): {Fail | e} Nat := f ()

-- Not: a handler's row comes from its clauses.
def handled (prog: () → {Fail | e} a): {Fail | e} a :=
  handle prog() with
    | return x => x
    | Fail.stop msg, _ => Fail.fail msg

-- Not: `List.map`'s own row is the callback's (`{e}`), so a call of it may
-- perform whatever the callback does, and the walk can't say which.
def mapped (xs: List Nat) (f: Nat → {Fail} Nat): {Fail} List Nat := List.map xs f

-- Not: `main`'s row is the runner's, so the lint leaves it alone.
def main(): {Fail, IO} () := IO.print "unused-ability"

test "the pure rows still give their values" :=
  Fail.toOption (() => pure 1) == Some 2
    && Fail.toOption (() => partial 5) == Some 5
    && Fail.toOption (() => callsPure [1, 2] "abc") == Some 5
