-- expect-warning: L-RANGE
-- A written `List.rangeFrom count start` is `start ..< start + count`: the
-- lint `range` (a hint) says so, since the count comes first and is easy to
-- misread. It has no fix: `List.range a b` is `List.rangeFrom (b - a) a`, so
-- the range is the call only for literal numbers, not the same term.
import Std (List, Nat)

def window (start count: Nat): List Nat := List.rangeFrom count start

def firstFive: List Nat := List.rangeFrom 5 0
