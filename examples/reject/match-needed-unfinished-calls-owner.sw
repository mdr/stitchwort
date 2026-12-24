-- expect-error: E-MATCH-MOTIVE
-- The named `match` in `bounded` has the `match` of `size` in its type,
-- which calls `nested` and so isn't finished before `nested` is. The error
-- says that, and that a top-level helper is the way round, as in `outer`.
namespace Example

import Std (Result)

type Sized = { size: Nat → Nat, bounded: ∀ (n: Nat) => size n <= size n + 1 }

def step (state: Nat): Result Nat Text := if state < 100 then Ok (state + 1) else Err "full"

theorem below ∀ (n: Nat): n <= n + 1 := arithmetic

def nested (depth: Nat): Sized := match depth with
  | 0 => { size = _ => 1, bounded = _ => byComputing }
  | Succ less => {
    size = n =>
      match step n with
        | Ok next => (nested less).size next
        | Err _ => 1,
    bounded = n =>
      match did: step n with
        | Ok next => below _
        | Err _ => below _
  }

def outer (inner: Sized): Sized := {
  size = n =>
    match step n with
      | Ok next => inner.size next
      | Err _ => 1,
  bounded = n =>
    match did: step n with
      | Ok next => below _
      | Err _ => below _
}

def nestedByHelper (depth: Nat): Sized := match depth with
  | 0 => { size = _ => 1, bounded = _ => byComputing }
  | Succ less => outer (nestedByHelper less)
