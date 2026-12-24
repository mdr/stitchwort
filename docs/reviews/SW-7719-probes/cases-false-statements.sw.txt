import Std (Fail, Nat, Option, Bool, List, Text)
type Small = { value: Nat, fits: value ≤ 10 }
def split (n: Nat): Option Small := if h: n ≤ 10 then Some { value = n, fits = h } else None
-- false ones: each should be a clear E-CASES
theorem f1 ∀ (n: Nat) (s: Small) (found: split n = Some s): s.value = n + 1 := cases
theorem f2 ∀ (n: Nat): split n = None := cases
theorem f3 ∀ (n m: Nat) (s: Small) (found: split n = Some s): s.value = m := cases
type Tri = { value: Nat, ok: 0 < value ∧ value ≤ 10 ∧ value ≠ 5 }
def tri (n: Nat): Option Tri := if h: 0 < n ∧ n ≤ 10 ∧ n ≠ 5 then Some { value = n, ok = h } else None
theorem f4 ∀ (n: Nat): (tri n).map (.value) = Some n := cases
theorem f5 ∀ (n: Nat) (h: 0 < n): (tri n).map (.value) = Some n := cases
