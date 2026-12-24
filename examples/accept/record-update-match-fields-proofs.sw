-- Plain `match`es in a record update's data fields, and named `match`es on
-- the same expression in two proof fields whose types go through those
-- data fields: the plain ones are lifted before the proof fields are
-- checked again, so each named `match` finds the expression under them.
namespace Probe

import Std (Result)

type Add = {
  fresh: Nat → Nat → Bool,
  apply: Nat → Result Nat Text,
  above: Nat → Nat,
  aboveFresh: ∀ (state gap: Nat) => fresh state (above state + gap) = True,
  does: Nat → Nat,
  saves: ∀ (state after: Nat) => apply state = Ok after → after = does state
}

def step (state: Nat): Result Nat Text := if state < 100 then Ok (state + 1) else Err "full"

theorem stepIs ∀ (state after: Nat) (stepped: step state = Ok after): after = state + 1 := match small: state < 100 with
  | True => (Result.okInjective stepped).flipped

def after (add: Add): Add := { add |
  fresh = state key =>
    match step state with
      | Ok middle => add.fresh middle key
      | Err _ => True,
  apply = state => (step state).flatMap add.apply,
  does = state => add.does (state + 1),
  saves = state after saved =>
    match did: step state with | Ok middle => rewrite <- stepIs state middle did then add.saves middle after saved,
  above = state =>
    match step state with
      | Ok middle => add.above middle
      | Err _ => 0,
  aboveFresh = state gap =>
    match did: step state with
      | Ok middle => add.aboveFresh middle gap
      | Err _ => byComputing
}
