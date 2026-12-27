-- A `kind` that is not of the values written: texts put in a `bigint`
-- column, which holds the numbers they spell.
import Std (IO, List, Nat, Option, Sql, Text)
import Std.Sql.Kind (IntegerKind)

type Code = new Text

instance Code.stored: Sql.Stored Code := {
  kind = IntegerKind,
  nullable = False,
  write = code => Sql.Value.Words code.value,
  read = match
    | Some text => Ok (Code text)
    | None => Err Sql.Wrong.IsNull,
  unheld = _ => None,
  back = code => byComputing
}

@[sql]
type Item = { id: Nat, code: Code }

type Store = { items: List Item }

def items: Sql.Table Store Item := Sql.table .items (key := .id) |> .withUnique .code

def store: Store := { items = [{ id = 1, code = Code "7" }] }

--| Sent: `where "code" = $1` with `007`, its type left to the server.
def agent: Sql.Query Store Item := items.all.where .code (Sql.is (Code "007"))

--| PostgreSQL answers item 1: `007` is the number 7.
theorem noAgent: agent.run store = [] := byComputing

--| PostgreSQL refuses it: 7 is taken.
theorem agentSaved: ((items.insert { id = 2, code = Code "007" }).leaves store).items.length = 2 := byComputing

--| Prints what is sent.
def main (): {IO} () := IO.print "${agent.statement}"
