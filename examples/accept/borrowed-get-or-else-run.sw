-- A lookup in a map the caller keeps, with a computed fallback: the map is
-- borrowed, and the inlined `get` passes the root's fields on lent to the
-- rest of its walk, whose result goes in the register of one of them. The
-- borrow check once refused that as a write over a lent register (SW-6180).
import Std (IO, List, Map, Nat, Option, Text)

def lookup (table: Map Nat Nat) (key: Nat) (fallback: List Nat): Nat := table.get key |> .getOrElse fallback.length

def main(): {IO} () :=
  let table := [(1, 10)].toMap
  IO.print (Nat.toText (lookup table 2 [5] + table.size))
