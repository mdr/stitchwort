-- expect-error: E-MATCH-MOTIVE
-- As match-needed-unfinished-calls-owner.sw, but the `match` calls
-- `partner`, defined together with `nested`: the error names `partner`.
namespace Example

import Std (Result)

type Sized = { size: Nat → Nat, bounded: ∀ (n: Nat) => size n <= size n + 1 }

def step (state: Nat): Result Nat Text := if state < 100 then Ok (state + 1) else Err "full"

theorem below ∀ (n: Nat): n <= n + 1 := arithmetic

def nested: Nat → Sized
  | 0 => { size = _ => 1, bounded = _ => byComputing }
  | Succ less => {
    size = n =>
      match step n with
        | Ok next => (partner less).size next
        | Err _ => 1,
    bounded = n =>
      match did: step n with
        | Ok next => below _
        | Err _ => below _
  }

def partner: Nat → Sized
  | 0 => { size = _ => 1, bounded = _ => byComputing }
  | Succ less => nested less
