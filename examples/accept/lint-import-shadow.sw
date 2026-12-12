-- expect-warning: L-IMPORT-SHADOW
-- A declaration of the module with a name an `import N (..)` of the same file
-- also brings: the module's own comes first, so the imported one is out of
-- reach unless written in full (`List.map`). It stays accepted, since it may
-- be on purpose; the lint `import-shadow` (a warning) says so.
import Std (Nat)
import Std.List (..)

def map (n: Nat): Nat := n + 1

def one: Nat := map 0

test "own map" := one == 1
