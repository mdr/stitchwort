-- `auto` proves `p ∨ q` from a fact in scope that is one of its sides, or a
-- part of one: what a condition says, or a hypothesis (SW-7890).
import Std (Nat)

def port (n: Nat) [auto known: n = 80 ∨ n = 443 ∨ n = 8080]: Nat := n

def plain (n: Nat): Nat := if n == 443 then port n else 0

def named (n: Nat): Nat := if h: n = 8080 then port n else 0

def given (n: Nat) (h: n = 80): Nat := port n

def withAnother (n k: Nat): Nat := if n == 443 && k < 5 then port n else 0

test "port" := plain 443 == 443 ∧ plain 80 == 0 ∧ named 8080 == 8080 ∧ withAnother 443 1 == 443
