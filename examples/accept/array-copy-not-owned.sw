-- expect-warning: W-ARRAY-COPY
-- A field read off a record parameter with a dot, the record used again:
-- the analysis doesn't own the field, so the change copies
-- (docs/codes/W-ARRAY-COPY.md). Matching the record apart instead says
-- why (`array-copy-live-record.sw`).
import Std (Array, Nat)

type Table = { cells: Array Nat, total: Nat }

def markKeep (table: Table) (i: Nat): Nat := (table.cells.set i 1).size + table.total
