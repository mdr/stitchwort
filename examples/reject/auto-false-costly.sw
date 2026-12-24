-- expect-error: E-AUTO-FALSE
-- A false test whose first part is costly to compute (SW-7725): saying
-- which part is false would compute it again, so the notes have a small
-- allowance of their own. When it runs out the error is the same one
-- without them, and the check goes on.
namespace Probe
import Std (Bool, List, Nat)

def slow (n: Nat): Bool := (List.range 0 n).foldLeft 0 (a k => a + k) == 1

def take (n: Nat) [auto ok: (slow n && n > 3) = True]: Nat := n

def use: Nat := take 20000
