-- `decreasing` in a row that says `Partial`: the measure bounds the
-- definition's own recursion, while the calls it makes may still not
-- finish. A line is sequenced with `Effect.bindD`, and a `let` with a fact
-- (docs/proposals/effectful-let-facts.md) with `Effect.bindAlwaysD`; their
-- congruences can't be stated in source, so `decreasing` builds them, as it
-- does `bindDv`'s.
import Std (Fail, List, Nat, Option)

def step (x: Nat): {Partial} Nat := x + 1

def headOf (xs: List Nat) (first: Nat) [auto isHead: xs.head = Some first]: Nat := first

-- A `let` of a call, then the recursive call: `Effect.bindD`.
def plain (n: Nat): {Partial} Nat
    decreasing n
:=
  match n with
    | Zero => 0
    | Succ m =>
      let a := step m
      let rest := plain m
      a + rest

-- A `let` with a fact, then the recursive call: `Effect.bindAlwaysD`.
def withFact (n: Nat) (xs: List Nat): {Fail, Partial} Nat
    decreasing n
:=
  match n with
    | Zero => step 0
    | Succ m =>
      let first := xs.head |> .orFail "empty"
      let rest := withFact m xs
      headOf xs first + rest

test "plain" := plain 3 == 6

test "with a fact" := Fail.toOption (() => withFact 2 [4]) == Some 9

test "with a fact, empty" := Fail.toOption (() => withFact 2 []) == None
