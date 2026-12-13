-- A `decreasing` definition whose body starts with `let x <- e` splits
-- there: `f.eq.continues…` where `e` gave a value (`e = Some x`, `e = Ok
-- x`) and the rest ran on it, below which the rest's own splits are
-- named as usual, and `f.eq.stops` where it short-circuited (`e = None`,
-- `e = Err err`). `f.induct` has a case for each (SW-6707).
import Std (List, Nat, Option, Or, Result, Text)

def step (links: List Nat) (at: Nat): Option Nat := match links with
  | [] => None
  | [x, .._] => if at < x then Some x else None

def follow (links: List Nat) (at fuel: Nat): Option Nat
    decreasing fuel
:=
  let next <- step links at
  if smaller: fuel - 1 < fuel then if next == 0 then Some 0 else follow links next (fuel - 1) else None

theorem followZero ∀ (links: List Nat) (at fuel: Nat): follow links at fuel = None ∨ follow links at fuel = Some 0 :=
  follow.induct links
    (at fuel result => result = None ∨ result = Some 0)
    (at fuel next isSome smaller zero => Inr byComputing)
    (at fuel next isSome smaller notZero ih => ih)
    (at fuel next isSome notSmaller => Inl byComputing)
    (at fuel isNone => Inl byComputing)
    at
    fuel

theorem followZeroByCases ∀ (links: List Nat) (at fuel: Nat):
    follow links at fuel = None ∨ follow links at fuel = Some 0 :=
  match induct (follow links at fuel) with
    | eqContinuesIfTrueIfTrue _ _ _ _ _ _ => Inr byComputing
    | eqContinuesIfTrueIfFalse _ _ _ _ _ _ ih => ih
    | eqContinuesIfFalse _ _ _ _ _ | eqStops _ _ _ => Inl byComputing

theorem followStops ∀ (links: List Nat) (at fuel: Nat): step links at = None → follow links at fuel = None :=
  follow.eq.stops links at fuel

-- On `Result`, the way that stops binds the error.
def first (xs: List Nat): Result Nat Text := match xs with
  | [] => Err "empty"
  | [x, .._] => Ok x

def walk (xs: List Nat) (fuel: Nat): Result Nat Text :=
  let n <- first xs
  if n == 0 then Ok fuel else Err "nonzero"

theorem walkStops ∀ (xs: List Nat) (fuel: Nat) (err: Text): first xs = Err err → walk xs fuel = Err err :=
  walk.eq.stops xs fuel err

theorem walkZero ∀ (xs: List Nat) (fuel n: Nat): first xs = Ok n → n == 0 → walk xs fuel = Ok fuel :=
  walk.eq.continues.ifTrue xs fuel n

-- Recursing after a `Result` `<-`: `decreasing` sees through the
-- `Result.flatMap` it desugars to by `Result.flatMapCong`.
def countdown (xs: List Nat) (fuel: Nat): Result Nat Text
    decreasing fuel
:=
  let n <- first xs
  if smaller: fuel - 1 < fuel then if n == 0 then Ok 0 else countdown xs (fuel - 1) else Err "out of fuel"

theorem countdownZero ∀ (xs: List Nat) (fuel: Nat): countdown xs fuel = Ok 0 ∨ (countdown xs fuel).isOk = False :=
  countdown.induct xs
    (fuel result => result = Ok 0 ∨ result.isOk = False)
    (fuel n isOk smaller zero => Inl byComputing)
    (fuel n isOk smaller notZero ih => ih)
    (fuel n isOk notSmaller => Inr byComputing)
    (fuel err isErr => Inr byComputing)
    fuel

theorem countdownZeroByCases ∀ (xs: List Nat) (fuel: Nat):
    countdown xs fuel = Ok 0 ∨ (countdown xs fuel).isOk = False :=
  match induct (countdown xs fuel) with
    | eqContinuesIfTrueIfTrue _ _ _ _ _ => Inl byComputing
    | eqContinuesIfTrueIfFalse _ _ _ _ _ ih => ih
    | eqContinuesIfFalse _ _ _ _ | eqStops _ _ _ => Inr byComputing

-- With `Some r` last, the rest is `e.map (x => r)`, which has no split
-- below the way that continues.
def bump (links: List Nat) (at: Nat): Option Nat :=
  let next <- step links at
  Some (next + 1)

theorem bumpContinues ∀ (links: List Nat) (at next: Nat): step links at = Some next → bump links at = Some (next + 1) :=
  bump.eq.continues links at next

-- An arm that starts with a `<-` on a `List` has no branches (the rest runs
-- on every element), so it is one case of `f.induct`, with its own
-- equation `f.eq2`.
def pairs: List Nat → List Nat
  | [] => []
  | [x, ..rest] =>
    let y <- rest
    if y == x then [] else pairs rest

theorem pairsSelf ∀ (xs: List Nat): pairs xs = pairs xs := match induct (pairs xs) with
  | eq1 => byComputing
  | eq2 _ _ _ => byComputing
