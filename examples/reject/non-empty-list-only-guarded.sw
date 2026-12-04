-- expect-error: E-TYPE-MISMATCH
-- A guarded item counts as a spread where a `NonEmptyList` is expected: when
-- its condition is false it is empty, so the literal needs a plain item.
import Std (NonEmptyList)

def wrap (c: Bool): NonEmptyList Nat := [if c => 1]
