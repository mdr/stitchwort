-- expect-error: E-IMPORT-UNKNOWN
-- `Std.Key` is the type and the namespace of its members: the type itself is
-- imported from `Std`.
import Std.Key (Key)

def one: Nat := 1
