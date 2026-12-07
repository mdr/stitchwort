-- expect-warning: W-MATCH-UNCONFIRMED
-- A `match` whose goal is too large to compute in full, where the
-- expression is found as written but checking the generalised goal would
-- compare huge values (each round of `outer` runs `inner`, which unfolds
-- `settle … 40`). The generalised check is capped by steps (reads of the
-- occurrences, the motive, and the unfolded read of a type), so it gives up
-- at once instead of comparing for minutes: the `match` falls back to the
-- goal as written, with `W-MATCH-UNCONFIRMED`, in about 2 s. (Before those
-- caps, SW-6127, SW-6198 and SW-6113, it failed with `E-RESOURCE`.)
-- With the call in a hypothesis instead it checks:
-- examples/accept/large-hypothesis-match.sw.
-- (examples/accept/as-written-unconfirmed.sw; goal-as-written.md stage 4)
import Std (Bool, Eq, List, Nat, Option, Void)

def step (n k: Nat): Nat := n * k + 1

def settle (x k: Nat): (rounds: Nat) → Option Nat
  | Zero => None
  | Succ more =>
    let next := step x k
    if next == x then Some x else settle next k more

def limit: Nat := 1000

def inner (x k: Nat): Nat := match settle x k 40 with
  | None => x
  | Some y => y

def outer (x k: Nat): (rounds: Nat) → Option Nat
  | Zero => None
  | Succ more =>
    let next := inner x k
    if next == x then Some x else outer next k more

theorem slowCheck ∀ (x k answer: Nat): outer x k 12 = Some answer → ∃ (y: Nat) => answer = y :=
  match found: outer x k 12 with
    | None => solved => Void.impossible (Option.noneNotSome answer solved)
    | Some y => solved => Witness y (Option.someInjective solved |> Eq.flipped)
