-- expect-error: E-UNKNOWN-FIELD
-- A method on a function that isn't applied, whose result isn't all known:
-- told that it is a function, not that it is a proof (SW-8735).
import Std (List)

def noneOf: List Nat := (x => []).reverse
