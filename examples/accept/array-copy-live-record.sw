-- expect-warning: W-ARRAY-COPY
-- An array matched out of a record whose same field is read again afterwards
-- is still held by the record, so changing it copies
-- (docs/codes/W-ARRAY-COPY.md).
import Std (Array, Nat)

type Table = { cells: Array Nat, total: Nat }

def markKeep (table: Table) (i: Nat): Nat := match table with
  | { cells, total } => (cells.set i 1).size + table.cells.size + total

def main(): {IO} () := IO.print (if markKeep { cells = Array.replicate 4 0, total = 3 } 1 = 11 then "ok" else "wrong")
