-- expect-warning: W-ARRAY-COPY
-- A record passed to a function that changes its array field, the record
-- used again afterwards: the function changes the array in place only when
-- nothing else holds the record, so the call copies it, and the warning
-- points at the use that still holds it (docs/codes/W-ARRAY-COPY.md).
-- Passing the record on at its last use is in place (`array-copy-none.sw`).
import Std (Array, Nat)

type Table = { cells: Array Nat, total: Nat }

def Table.mark (table: Table) (i: Nat): Table := match table with | { cells, total } => { cells = cells.set i 1, total }

def markKeep (table: Table) (i: Nat): Nat := (table.mark i).total + table.cells.size
