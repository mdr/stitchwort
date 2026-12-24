-- expect-error: E-TYPE-MISMATCH
-- Two mistakes: `"a"` isn't a number, and `size` isn't 5. The second is
-- only met when the `match` holding it is tried on its own, after the first
-- has failed the body; it is shown with the first, not in its place.
namespace Example

import Std (Result)

def step (state: Nat): Result Nat Text := if state < 100 then Ok (state + 1) else Err "full"

def sized (depth: Nat) (flag: Bool): Nat :=
  let size := match step depth with
    | Ok next => next
    | Err _ => 1
  let other: Nat := match flag with
    | True =>
      let wrong: size = 5 := byComputing
      1
    | False => 2
  other + "a"
