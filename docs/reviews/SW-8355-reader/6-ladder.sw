-- Finding 6. A recursive function that asks its own result: the steps of a
-- proof by computing were a fixed number for each level and now double.
import Std (List, Nat, Set)

def ladder: Nat → List Nat
  | 0 => [0]
  | Succ k => if k ∈ (ladder k).toSet then [Succ k, k] else [k]

theorem top: (ladder 14).length ≤ 2 := byComputing

def steps: Nat → Nat
  | 0 => 0
  | Succ k => if steps k ∈ 3 ..< 9 then 0 else steps k + 1

theorem stepsTop: steps 12 ≤ 20 := byComputing
