-- expect-warning: W-ARRAY-COPY
-- A field read off a record parameter with a dot, the same field read again:
-- the record still holds the array, and the warning says so, as it does for
-- an array matched out of the record (`array-copy-live-record.sw`,
-- docs/codes/W-ARRAY-COPY.md).
import Std (Array, Nat)

type Table = { cells: Array Nat, total: Nat }

def markKeep (table: Table) (i: Nat): Nat := (table.cells.set i 1).size + table.cells.size
