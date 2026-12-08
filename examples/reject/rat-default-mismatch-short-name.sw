-- expect-error: E-TYPE-MISMATCH
-- A decimal with nothing to say its type is a `Rat`, and a message names it
-- `Rat`, not `Std.Rat`, though the file never imported it.
def f (n: Nat): Nat := n

test "t" := f 0.5 == 0
