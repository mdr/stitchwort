-- expect-error: E-PARSE
-- A definition's parameter needs a name, unlike a lambda's: the note says what
-- to write for one that isn't used (SW-8790).
import Std (List, Nat)

def constant (xs: List Nat): List Nat := xs.map (_ => 1)

def named (_count: Nat) (n: Nat): Nat := n

def unnamed (_: Nat) (n: Nat): Nat := n
