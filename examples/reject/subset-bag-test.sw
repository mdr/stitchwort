-- expect-error: E-TYPE-MISMATCH
-- Where a `Bool` is expected `a ⊆ b` is a test, which needs a list or a
-- set on its left: a bag (or a map) has no test of all its members.
import Std (Bag)

def stocked (order: Bag Text) (shelf: List Text): Bool := order ⊆ shelf
