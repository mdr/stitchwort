-- expect-error: E-TYPE-MISMATCH
-- A decimal beside a `Nat` operand can't be a `Nat`; the note names both
-- ways out, `n.toRat` and `Float.ofNat n` (docs/proposals/rat-default-decimals.md §4.2).
def halfMore (n: Nat): Bool := n + 0.5 == 1.5
