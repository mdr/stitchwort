-- expect-error: E-AUTO-STUCK
-- What the condition says, `n = 81`, is neither side; nor is
-- one of them known where the condition allows another number.
import Std (Nat)

def port (n: Nat) [auto known: n = 80 ∨ n = 443]: Nat := n

def plain (n: Nat): Nat := if n == 81 then port n else 0

def either (n: Nat): Nat := if n == 80 || n == 81 then port n else 0
