-- A named `match` in a proof field of a record literal finds its
-- expression in a hypothesis whose type goes through a sibling field's
-- `match` on the same expression, while another field's `match` holds a
-- lambda in an arm: no `W-MATCH-NOT-FOUND` is left from a way of checking
-- the literal that was given up.
namespace Probe

import Std (Result)

type Write = {
  steps: List Text,
  apply: Nat → Result Nat Text,
  saves: ∀ (state after: Nat) => apply state = Ok after → after = state + 1
}

def refusal (names: List Text): Option Text := match names with
  | [] => None
  | [name, .._] => Some name

def insert (names: List Text): Write := {
  steps = match refusal names with
    | Some _ => []
    | None => names.map (name => name ++ "!"),
  apply = state =>
    match refusal names with
      | Some clash => Err clash
      | None => Ok (state + 1),
  saves = state after saved => match fit: refusal names with | None => (Result.okInjective saved).flipped
}
