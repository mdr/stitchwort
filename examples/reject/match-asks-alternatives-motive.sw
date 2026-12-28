-- expect-error: E-CANNOT-INFER
-- The alternatives say that `acc` is a `Nat`, but the `match` is then checked
-- like any other (SW-929), and generalising `List.length [acc]`, which is 1,
-- makes `q`'s type ill-formed: what they say isn't enough, and the first error
-- stands. Pairs with accept/match-asks-its-alternatives.sw; with `acc: Nat`
-- written it is E-MATCH-MOTIVE.

import Std (List)

type Tagged: Nat → Type = | One: Tagged 1

def one (m: Nat) (t: Tagged m): Bool → Nat
  | True => m
  | False => 0

def plus (a b: Nat): Nat := a + b

def later (b: Bool) (q: one 1 One b = 1) (n: Nat): Nat :=
  let g := acc =>
    match List.length [acc] with
      | Zero => 0
      | Succ k => plus acc k
  n
