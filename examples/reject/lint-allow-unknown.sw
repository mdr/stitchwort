-- expect-error: E-ATTRIBUTE
-- `@[allow "name"]` names a lint; a name that isn't one is refused, with
-- the nearest, so a typo doesn't leave the lint on.
import Std (List, Nat)

@[allow "match-sone"]
def next (xs: List Nat): List Nat := xs.map (x => x + 1)
