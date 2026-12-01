-- Goals show a set's or a map's membership as written, `x ∈ s` and
-- `x ∉ s`, (`s.contains x = True`, which printed as `s.contains x`).
import Std (Map, Set)

theorem shown ∀ (x: Nat) (s: Set Nat) (m: Map Nat Text)
    (inSet: x in s)
    (outSet: x !in s)
    (inMap: x in m):
    x in s && x in m :=
  ?
