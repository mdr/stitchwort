-- expect-error: E-ARITHMETIC
-- Facts with no name of their own are listed by where they come from: the
-- test of an `if` or of a guard, and what the left of an `&&` says.
import Std (Bool, Nat)

def gap (a b: Nat) (h: a < b): Nat := b - a

def ofIf (n m: Nat): Nat := if n < m then gap (n + 1) m arithmetic else 0

def ofGuard (m: Nat): Nat → Nat
  | n if n < m => gap (n + 1) m arithmetic
  | _ => 0

def ofAnd (n m: Nat): Bool := n < m && gap (n + 1) m arithmetic < 4
