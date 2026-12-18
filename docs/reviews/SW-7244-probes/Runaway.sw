-- SW-7244 probe: a runaway partial recursion that is not a tail call.
-- Today it stops with E-RESOURCE ("recursed more deeply than allowed"),
-- exit 2 (docs/proposals/partial-as-recursion.md §2.4).
--
--   $ stitchwort run --native Runaway.sw
import Std (Nat, IO)

def down (n: Nat): {Partial} Nat := 1 + down (n + 1)

def main(): {IO, Partial} () := IO.print (Nat.toText (down 0))
