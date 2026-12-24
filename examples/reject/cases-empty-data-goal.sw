-- expect-error: E-CASES
-- `cases` is a proof. With an `Empty` in scope it proves any proposition,
-- but it doesn't make a `Nat` (SW-7740).
import Std (Empty)

def data (e: Empty): Nat := cases
