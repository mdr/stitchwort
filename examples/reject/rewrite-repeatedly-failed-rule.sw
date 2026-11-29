-- expect-error: E-UNKNOWN-NAME

import Std (Nat)

-- A rule naming a definition that failed to check adds no error of its
-- own: `bad`'s is the one to fix, and `t` waits for it.
def bad (n: Nat): Nat := n + undefinedThing

theorem t ∀ (n: Nat): bad n = bad n + 0 := rewrite repeatedly [bad]
