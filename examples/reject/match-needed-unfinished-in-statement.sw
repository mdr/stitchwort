-- expect-error: E-MATCH-MOTIVE
-- A `match` with a name on another `match`, in a statement: the inner one
-- isn't finished when the outer one's type needs it. With a top-level
-- helper in its place, as in `byHelper`, the statement checks.
namespace Example

import Std (Result)

def step (state: Nat): Result Nat Text := if state < 100 then Ok (state + 1) else Err "full"

theorem direct ∀ (n: Nat):
    (match same: (match step n with
      | Ok next => next
      | Err _ => 1) with
      | 0 => 1
      | Succ less => 1)
      = 1 :=
  byComputing

def after (n: Nat): Nat := match step n with
  | Ok next => next
  | Err _ => 1

theorem byHelper ∀ (n: Nat):
    (match same: after n with
      | 0 => 1
      | Succ less => 1)
      = 1 :=
  match after n with
    | 0 => byComputing
    | Succ less => byComputing
