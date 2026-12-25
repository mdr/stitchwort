-- What a person sees: goals and failed proofs under a membership.
import Std (Bool, List, Map, Nat, Set, Text)
def g1 (n: Nat) (s: Set Nat): Nat := if n ∈ s then ? else ?
def g2 (n: Nat) (s: List Nat) (t: Set Nat): Bool := (n ∈ s && n ∉ t) && ?
def g3 (n: Nat) (s: List Nat) (t: Set Nat): Bool := n ∈ s || n ∉ t || ?
theorem g4 ∀ (n: Nat): n < 20 := if n ∈ 3 ..< 9 then ? else ?
theorem g5 ∀ (n: Nat) (m: Map Nat Text): n < 20 := if !(n ∈ m) then ? else ?
