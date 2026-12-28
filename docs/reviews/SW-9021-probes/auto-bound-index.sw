namespace Probe

import Std (Nat, List)

type Below (limit: Nat): Nat → Prop =
  | IsBelow (n: Nat) (h: n < limit): Below limit n

def cap: Nat := 10

def clamp (n: Nat): Nat := if n < 10 then n else 9

-- Meant: `Below cap (clamp n)`. `cpa` is a misspelling.
theorem clampBelow ∀ (n: Nat) (h: Below cpa n): Below cpa n := h

-- Meant: a statement about the list given. `yz` is a misspelling of `ys`.
theorem memAppend ∀ (x: Nat) (xs ys: List Nat) (h: x ∈ xs): x ∈ xs ++ yz := ?
