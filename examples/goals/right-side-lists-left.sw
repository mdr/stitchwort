-- A `?` in the right side of `&&` or `||` lists what the left side says there,
-- as one in a branch of `if` does.
import Std (Bool, Nat)

def small (n: Nat) (use: n ≤ 6 → Bool): Bool := n <= 5 && use ?

def large (n: Nat) (use: n ≤ 6 → Bool): Bool := 7 <= n || use ?
