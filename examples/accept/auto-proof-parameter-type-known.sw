-- Beside `auto-proof-parameter-type-unknown.sw`: something says the type of `k`,
-- if only later (SW-8179).
import Std (List, Nat)

def least (n: Nat) [auto fits: n ≤ 3]: Nat := n

def ignore (f: a → b): Nat := 1

def written: Nat := ignore ((k: Nat) => least 2)
def given: Nat := ignore [a := Nat] (k => least 2)
def later: List Nat := [1, 2].map (k => least 2)
