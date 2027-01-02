-- A variable that the inner calls give other values stands after the colon, so
-- each induction hypothesis is about any (SW-9447).
import Std (List, Nat, Option)

def walk (fuel: Nat) (todo: List Nat) (sum: Nat): Option Nat
    decreasing (fuel, todo.length)
:=
  match fuel, todo with
    | _, [] => Some sum
    | 0, _ => None
    | Succ less, [n, ..rest] =>
      match walk less [n / 2] (sum + n) with
        | None => None
        | Some inner => walk (Succ less) rest inner

theorem grows ∀ (fuel: Nat) (todo: List Nat) (sum: Nat): ∀ (out: Nat) => walk fuel todo sum = Some out → sum ≤ out :=
  match induct (walk fuel todo sum) with
    | eq1 total _ => out ran => arithmetic [Option.someInjective ran]
    | eq2 _ _ _ => out ran => (match ran with | ())
    | eq3None _ _ _ _ _ _ => out ran => (match ran with | ())
    | eq3Some total less n rest inner found first second => out ran =>
      let here := first inner found
      let there := second out ran
      arithmetic
