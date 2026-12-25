import Std (Bool, List, Map, Nat, Set, Text)
def need (n: Nat) (s: Set Nat) [auto ok: n ∈ s]: Nat := n
def e1 (n m: Nat) (s: Set Nat): Nat := if n ∈ s then need m s else 0
def e2 (n: Nat) (s t: Set Nat): Nat := if n ∈ s then need n t else 0
def e3 (n: Nat) (s: Set Nat): Nat := if n ∈ s then 0 else need n s
theorem e4 ∀ (n: Nat): n < 8 := if n ∈ 3 ..< 9 then arithmetic else arithmetic
def e5 (n: Text) (s: Set Nat): Nat := if n ∈ s then 1 else 2
def e6 (n s: Nat): Nat := if n ∈ s then 1 else 2
def e7 (n: Nat) (s: Text): Nat := if n ∈ s then 1 else 2
def e8 (n: Nat → Nat) (s: List (Nat → Nat)): Nat := if n ∈ s then 1 else 2
def e9 (n: Nat) (s: Set Nat): Nat := if n ∈ s && x > 3 then 1 else 2
def e10 (n: Nat): Nat := if n ∈ 3 ..< "a" then 1 else 2
def e11 [k: Type] (n: k) (s: List k): Nat := if n ∈ s then 1 else 2
def e12 [k: Type] (n: k) (s: List k): Bool := n ∉ s && True
def e13 (n: Nat) (s: Set Nat): Nat := if n ∈ s ∧ n = n then 1 else "a"
