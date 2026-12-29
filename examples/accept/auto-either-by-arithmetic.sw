-- In a file that uses `arithmetic`, `auto` proves a disjunction about numbers
-- by it too: a side that follows from the facts, and one side in each case of a
-- condition `a || b` (SW-7890).
import Std (Nat)

def port (n: Nat) [auto known: n = 80 ∨ n = 443]: Nat := n

def either (n: Nat): Nat := if n == 443 || n == 80 then port n else 0

def low (n: Nat) [auto known: n < 1024 ∨ n = 8080]: Nat := n

def lower (n: Nat): Nat := if n < 100 then low n else 0

theorem lowerSmall ∀ (n: Nat) (h: 100 ≤ n): lower n < 5 := cases then arithmetic

test "ports" := either 80 == 80 ∧ either 81 == 0 ∧ lower 5 == 5
