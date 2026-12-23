-- Every way of placing N queens on an N by N board so that no two attack each
-- other, one row at a time: `Each.each` chooses the column, `Each.require`
-- drops a choice under attack, and `Each.collect` gathers every solution. The
-- handler resumes once per column. The argument is N (default 12, which
-- gives 14200).
--
-- Lean has no handler that resumes several times, so this program has no
-- counterpart there: the Lean one is backtracking over lists, and the pair is
-- a mixed one.
import Std (Each, Fail, IO, List, Nat)

--| Whether a queen in `column` is clear of those in `placed`, the nearest row
--| first, `distance` rows away.
def safe (column distance: Nat): List Nat → Bool
  | [] => True
  | [queen, ..rest] =>
    column != queen && column + distance != queen && queen + distance != column && safe column (distance + 1) rest

--| The columns of the queens once `rows` more rows are filled.
def place (columns: List Nat): Nat → List Nat → {Each} List Nat
  | Zero, placed => placed
  | Succ rows, placed =>
    let column := Each.each columns
    Each.require (safe column 1 placed)
    place columns rows [column, ..placed]

def main(): {IO, Fail} () :=
  let size := match IO.args() with
    | [] => 12
    | [text] => Fail.need text.toNat "expected no arguments, or a size"
    | _ => Fail.fail "expected no arguments, or a size"
  let columns := List.range 0 size
  let solutions := Each.collect (() => place columns size [])
  IO.print "${solutions.length}"
