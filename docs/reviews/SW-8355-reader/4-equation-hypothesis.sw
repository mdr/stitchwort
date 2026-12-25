-- Finding 4. The hypothesis of a guarded arm's equation, on a list, was the
-- test `s.contains n = True` (or `= False`) and is now `n ∈ s` (or `n ∉ s`).
import Std (Bool, List, Nat)

def pick (s: List Nat): Nat → Nat
  | n if n ∈ s => n
  | _ => 0

theorem pickIn ∀ (s: List Nat) (n: Nat) (h: s.contains n = True): pick s n = n := pick.eq1 s n h

theorem pickOut ∀ (s: List Nat) (n: Nat) (h: s.contains n = False): pick s n = 0 := pick.eq2 s n h

def keep (s: List Nat): List Nat → List Nat
  | [] => []
  | [n, ..rest] if n ∈ s => keep s rest
  | [n, ..rest] => [n, ..keep s rest]

theorem keepLength ∀ (s xs: List Nat): (keep s xs).length ≤ xs.length :=
  keep.induct s
    (xs result => result.length ≤ xs.length)
    byComputing
    (n rest (h: s.contains n = True) ih => arithmetic)
    (n rest (h: s.contains n = False) ih => arithmetic)
    xs
