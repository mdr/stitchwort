-- `f.induct` for a function on a `Vec`, whose length each pattern refines:
-- the motive takes the length too, and a case has it as its first variable
-- (SW-8976).
import Std (List, Nat, Vec)

def total: Vec Nat n → Nat
  | [] => 0
  | [x, ..rest] => x + total rest

theorem totalIsTheLists ∀ [n: Nat] (xs: Vec Nat n): total xs = xs.toList.sum := match induct (total xs) with
  | eq1 => byComputing
  | eq2 n x rest ih => arithmetic [List.sumCons x rest.toList]

-- Two of one length: the cases with one empty aren't there.
def dot: Vec Nat n → Vec Nat n → Nat
  | [], [] => 0
  | [x, ..xs], [y, ..ys] => x * y + dot xs ys

theorem dotCommutes ∀ [n: Nat] (xs ys: Vec Nat n): dot xs ys = dot ys xs := match induct (dot xs ys) with
  | eq1 => byComputing
  | eq2 n x xs y ys ih => arithmetic [ih]

-- A call inside a `match` on a `Vec` that isn't the last step, and needs
-- nothing that the `match` binds: its hypothesis is as if it were outside.
def sumHeads: List (Vec Nat 2) → Nat
  | [] => 0
  | [v, ..rest] => 1 + (match v with | [x, .._] => x + sumHeads rest)

theorem sumHeadsFits ∀ (vs: List (Vec Nat 2)): vs.length ≤ sumHeads vs := match induct (sumHeads vs) with
  | eq1 => arithmetic
  | eq2 v rest ih =>
    match v with
      | [x, .._] => arithmetic [ih]
