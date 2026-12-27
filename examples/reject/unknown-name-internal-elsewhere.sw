-- expect-error: E-UNKNOWN-NAME
-- `Empty` needs an import, and the only one offered is `Std.Empty`: not the
-- constructor of `Effects`, which only the library can name.
import Std (Nat)

def nothing (x: Empty): Nat := 0
