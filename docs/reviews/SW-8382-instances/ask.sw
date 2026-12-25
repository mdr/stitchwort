-- A program that asks the database itself, and answers the model as it likes.
import Std (Fail, IO, List, Nat, Result, Sql, Text)
import Std.Sql.Answer (Broken, Cells, Known)
import Std.Sql.Way (Kept)

def count: {Sql (List Nat), Fail} Nat := match Sql.ask { text = "select 1", values = [] } with
  | Known _ _ => 42
  | Cells _ _ => 1
  | Broken why => Fail.fail why

--| Over a database the program answers 1.
theorem countIs42: (Sql.onModel [7] Kept (() => Fail.toResult (() => count))).snd = Ok 42 := byComputing

--| What a hand-written handler answers, on the model or not.
def main (): {IO} () := IO.print "${(Sql.onModel [7] Kept (() => Fail.toResult (() => count))).snd.isOk}"
