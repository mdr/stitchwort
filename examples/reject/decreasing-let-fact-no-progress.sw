-- expect-error: E-DECREASING
-- A recursive call after a `let` with a fact, passing the same `n`: the
-- measure doesn't go down, and following the call through the twin of
-- `bind` that hands on the fact still reports it. In a row with a variable
-- the twin is `Effect.bindAlwaysDv`, whose congruence `decreasing` builds;
-- in a stored row it is `Effect.bindAlways`, through `Effect.bindAlwaysCong`.
import Std (Fail, List, Nat, Option)
import Std.Effect (Effects)

def headOf (xs: List Nat) (first: Nat) [auto isHead: xs.head = Some first]: Nat := first

def open (n: Nat) (xs: List Nat) (g: Nat → {e} Nat): {Fail | e} Nat
    decreasing n
:=
  match n with
    | Zero => g 0
    | Succ m =>
      let first := xs.head |> .orFail "empty"
      let rest := open n xs g
      headOf xs first + rest

type Step (e: Effects) = { run: Nat → {e} Nat }

def stored (n: Nat) (xs: List Nat) (step: Step e): {Fail | e} Nat
    decreasing n
:=
  match n with
    | Zero => step.run 0
    | Succ m =>
      let first := xs.head |> .orFail "empty"
      let rest := stored n xs step
      headOf xs first + rest
