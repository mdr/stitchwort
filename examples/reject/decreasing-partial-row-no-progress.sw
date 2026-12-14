-- expect-error: E-DECREASING
-- A recursive call passing the same `n`, in a row that says `Partial`: the
-- measure doesn't go down, and following the call through `Effect.bindD`,
-- or `Effect.bindAlwaysD` after a `let` with a fact, still reports it.
import Std (Fail, List, Nat, Option)

def step (x: Nat): {Partial} Nat := x + 1

def headOf (xs: List Nat) (first: Nat) [auto isHead: xs.head = Some first]: Nat := first

def plain (n: Nat): {Partial} Nat
    decreasing n
:=
  match n with
    | Zero => 0
    | Succ m =>
      let a := step m
      let rest := plain n
      a + rest

def withFact (n: Nat) (xs: List Nat): {Fail, Partial} Nat
    decreasing n
:=
  match n with
    | Zero => step 0
    | Succ m =>
      let first := xs.head |> .orFail "empty"
      let rest := withFact n xs
      headOf xs first + rest
