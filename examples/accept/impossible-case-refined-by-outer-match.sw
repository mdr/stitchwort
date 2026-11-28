-- A hypothesis refined by an outer `match` can rule out a case of an inner
-- one on a variable the outer one bound, named or not. Here `h` is bound
-- before `values`, but in the `Ok values` arm its type mentions `values`,
-- and in the `[]` case it is `Err "empty" = Ok ys`, which can't hold, so
-- the arm is left out (SW-5040).

import Std (List, Nat, Result, Text)

def check (xs: List Nat): Result (List Nat) Text := match xs with
  | [] => Err "empty"
  | [x, ..rest] => Ok [x, ..rest]

theorem unnamed ∀ (r: Result (List Nat) Text) (ys: List Nat) (h: r.flatMap check = Ok ys): r = Ok ys := match r with
  | Ok values =>
    match values with
      | [first, ..rest] => rewrite (Result.okInjective h).flipped

theorem named ∀ (r: Result (List Nat) Text) (ys: List Nat) (h: r.flatMap check = Ok ys): r = Ok ys := match r with
  | Ok values =>
    match v: values with
      | [first, ..rest] => rewrite (Result.okInjective h).flipped

theorem direct ∀ (values ys: List Nat) (h: (Ok values: Result (List Nat) Text).flatMap check = Ok ys): values = ys :=
  match values with | [first, ..rest] => Result.okInjective h
