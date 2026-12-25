-- Finding 2. `cases` under a range with literal ends, in a proof whose own
-- condition or guard it is: 2 to 4 ms before, 0.3 to 18 s now.
import Std (List, Nat)

def clamp (k: Nat): Nat := if k ∈ 0 ..< 24 then k else 0

theorem clampLe ∀ (k: Nat): clamp k ≤ k := if k ∈ 0 ..< 24 then cases else cases

theorem clampBelow ∀ (k: Nat): clamp k < 24 := if k ∈ 0 ..< 24 then (cases then arithmetic) else cases

theorem clampGuard ∀ (k: Nat): clamp k ≤ k := match k with
  | j if j ∈ 0 ..< 24 => cases
  | _ => cases
