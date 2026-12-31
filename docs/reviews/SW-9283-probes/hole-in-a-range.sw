-- `_` isn't found where the list of the fact is a range, which computes to a literal.
import Std (List, Nat)

theorem small: (0 ..< 5).all (< 9) := byComputing

theorem refused ∀ (n: Nat) (inside: n ∈ 0 ..< 5): n < 9 := (List.allMember _ _ small n inside).read

theorem accepted ∀ (n: Nat) (inside: n ∈ 0 ..< 5): n < 9 := (List.allMember (< 9) (0 ..< 5) small n inside).read
