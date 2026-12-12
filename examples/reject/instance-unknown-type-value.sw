-- expect-error: E-INSTANCE-UNKNOWN-TYPE
-- Nothing says what the set's elements are, so the compiler can't tell
-- which type's `Ord` to use. The value itself needs its type, as in
-- `(Set.empty: Set Nat)`; the note says so (SW-6590).

import Std (Set)

def main: Nat := Set.empty.size
