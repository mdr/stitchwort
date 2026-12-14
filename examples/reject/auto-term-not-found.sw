-- expect-error: E-AUTO-FALSE
-- `auto` asks for what an `[auto]` parameter would be given, so with no fact
-- and nothing to run, it fails as that parameter would.

import Std (Nat, auto)

def need (n: Nat) (positive: 0 < n): Nat := n

def bad: Nat := need 0 auto
