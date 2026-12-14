-- `decreasing` through a `let` with a fact (docs/proposals/effectful-let-facts.md):
-- the line is sequenced with a twin of `bind` whose continuation takes the
-- result and the fact, and the recursive call is inside that continuation.
-- In a closed row the twin is `Effect.bindAlways`, whose congruence is
-- `Effect.bindAlwaysCong`; in a row `{e}` that may be partial it is
-- `Effect.bindAlwaysDv`, whose congruence can't be stated in source, so
-- `decreasing` builds it, as it does `bindDv`'s.
import Std (Fail, List, Nat, Option)
import Std.Effect (Effects)

def headOf (xs: List Nat) (first: Nat) [auto isHead: xs.head = Some first]: Nat := first

-- A closed row.
def closed (n: Nat) (xs: List Nat): {Fail} Nat
    decreasing n
:=
  match n with
    | Zero => 0
    | Succ m =>
      let first := xs.head |> .orFail "empty"
      let rest := closed m xs
      headOf xs first + rest

-- A row with a variable: the line is passed to `Effect.bindAlwaysDv`.
def open (n: Nat) (xs: List Nat) (g: Nat → {e} Nat): {Fail | e} Nat
    decreasing n
:=
  match n with
    | Zero => g 0
    | Succ m =>
      let first := xs.head |> .orFail "empty"
      let rest := open m xs g
      headOf xs first + rest

-- A row stored in data has no divergence index, so the line is passed to
-- `Effect.bindAlways`, as in a closed row.
type Step (e: Effects) = { run: Nat → {e} Nat }

def stored (n: Nat) (xs: List Nat) (step: Step e): {Fail | e} Nat
    decreasing n
:=
  match n with
    | Zero => step.run 0
    | Succ m =>
      let first := xs.head |> .orFail "empty"
      let rest := stored m xs step
      headOf xs first + rest

test "closed" := Fail.toOption (() => closed 3 [2, 5]) == Some 6

test "closed, empty" := Fail.toOption (() => closed 3 []) == None

test "open, pure" := Fail.toOption (() => open 3 [2] (x => x + 1)) == Some 7

test "open, empty" := Fail.toOption (() => open 2 [] (x => x + 1)) == None

test "stored" := Fail.toOption (() => stored 2 [4] { run = x => x + 1 }) == Some 9
