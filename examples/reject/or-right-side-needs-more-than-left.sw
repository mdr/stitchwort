-- expect-error: E-AUTO-STUCK
-- The right side of `||` knows only that the left is false: here that
-- `xs.length < i`, which doesn't say `i < xs.length`, as `getLt` asks.
def atMostOrIs (xs: List Nat) (i x: Nat): Bool := i <= xs.length || xs.getLt i == x
