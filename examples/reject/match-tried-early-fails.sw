-- expect-error: E-MATCH-MOTIVE
-- The mistake is `size = 5`. The body fails first at the named `match`,
-- whose type needs `size`'s `match` finished; that one is finished early
-- together with `other`'s, which fails for the mistake. The error shows it.
namespace Example

import Std (Result)

def step (state: Nat): Result Nat Text := if state < 100 then Ok (state + 1) else Err "full"

theorem below ∀ (n: Nat): n <= n + 1 := arithmetic

def sized (depth: Nat) (flag: Bool): Nat :=
  let size := match step depth with
    | Ok next => next
    | Err _ => 1
  let other: Nat := match flag with
    | True =>
      let wrong: size = 5 := byComputing
      1
    | False => 2
  let fine: size <= size + 1 := match did: step depth with
    | Ok next => below _
    | Err _ => below _
  other
