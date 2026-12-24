-- expect-error: E-LOCAL-DEFINITION
-- The type of the named `match` mentions a local definition that isn't
-- finished: in `sized` because the body's mistake, `go 1 = 500`, keeps it
-- out, and in `left` because it calls `right`, which is checked together
-- with `left`. The error doesn't say that local definitions belong in a
-- body, which is where these are, and names `right`, not `left`.
namespace Example

import Std (Result)

def step (state: Nat): Result Nat Text := if state < 100 then Ok (state + 1) else Err "full"

theorem below ∀ (n: Nat): n <= n + 1 := arithmetic

def sized (depth: Nat) (flag: Bool): Nat :=
  def go (k: Nat): Nat := k + depth
  let other: Nat := match flag with
    | True =>
      let wrong: go 1 = 500 := byComputing
      1
    | False => 2
  let fine: go 3 <= go 3 + 1 := match did: step depth with
    | Ok next => below _
    | Err _ => below _
  other

def left: Nat → Nat
  | 0 => 0
  | Succ rest =>
    def go (k: Nat): Nat := k + right rest
    let fine: go 3 <= go 3 + 1 := match did: step rest with
      | Ok next => below _
      | Err _ => below _
    go 4

def right: Nat → Nat
  | 0 => 0
  | Succ rest => left rest
