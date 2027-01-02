-- expect-error: E-TYPE-MISMATCH
-- The first inner call gives `Some inner`, but the induction hypotheses are
-- about the theorem's `out`. With `∀ (out: Nat) => …` after the colon they are
-- about any (`examples/accept/match-induct-varied-variable.sw`, SW-9447).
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

theorem grows ∀ (fuel: Nat) (todo: List Nat) (sum out: Nat) (ran: walk fuel todo sum = Some out): sum ≤ out :=
  match induct (walk fuel todo sum) with
    | eq1 total _ => arithmetic [Option.someInjective ran]
    | eq2 _ _ _ => (match ran with | ())
    | eq3None _ _ _ _ _ _ => (match ran with | ())
    | eq3Some total less n rest inner found first second =>
      let here := first found
      let there := second ran
      arithmetic
