-- expect-error: E-REFL
-- `byComputing` where a side waits for an implicit argument that nothing says:
-- the error says it can't tell, and what the unknown is, and not that the sides
-- differ, unless they do whatever it is (`differs`) (SW-8813).
import Std (Nat, Bool)

def pick: (b: Bool) → (n: Nat) → Nat
  | True, n => n
  | False, _ => 0

def held [b: Bool] (n: Nat) (h: pick b n = n): Nat := n

def heldBeside [b: Bool] (n: Nat) (h: (pick b n, n) = (n, 1)): Nat := n

def waits: Nat := held 3 byComputing

def said: Nat := held [b := True] 3 byComputing

def differs: Nat := heldBeside 3 byComputing
