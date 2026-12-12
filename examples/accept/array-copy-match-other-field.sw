-- Another field of the matched record, read after the change, holds nothing
-- of the array, so changing it makes no copy and there is no warning
-- (`array-copy-live-record.sw` reads the same field).
import Std (Array, Nat)

type Table = { cells: Array Nat, total: Nat }

def markKeep (table: Table) (i: Nat): Nat := match table with | { cells, total } => (cells.set i 1).size + table.total

def main(): {IO} () := IO.print (if markKeep { cells = Array.replicate 4 0, total = 3 } 1 = 7 then "ok" else "wrong")
