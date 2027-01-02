--| `out` is an argument of the theorem, so the hypothesis of the nested call
--| is about `out` too, and can't be used for the inner result.
import Std (List, Nat, Option)

type Tree = | Leaf | Node (trees: List Tree)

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
  match induct (walk fuel todo sum) with ?
