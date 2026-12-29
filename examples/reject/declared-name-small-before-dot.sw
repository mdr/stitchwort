-- expect-error: E-PARSE
-- What is before a `.` in a declared name starts with a capital letter: the
-- error is at the dot and gives two names that can be declared.
import Std (Nat)

theorem move.keepsCount ∀ (n: Nat): n = n := byComputing

def List.map.twice (n: Nat): Nat := n + n
