-- expect-error: E-STD-INTERNAL
-- `Std.Empty` isn't imported, and the `Empty` that `Effects` brings is the
-- library's own (examples/accept/import-effects-empty.sw).
import Std (Nat)
import Std.Effect (Effects)

def nothing (x: Empty): Nat := 0
