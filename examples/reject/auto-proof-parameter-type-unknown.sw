-- expect-error: E-UNSOLVED
-- Nothing says the type of `k`: that is told, and not a type that the search for
-- `least`'s proof tried for it (SW-8179).
import Std (List, Nat)

def least (n: Nat) [auto fits: n ≤ 3]: Nat := n

def ignore (f: a → b): Nat := 1

def once: Nat := ignore (k => least 2)
def nested: Nat := ignore (k => ignore (j => least 2))
