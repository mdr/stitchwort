-- Chapter 14: somebody else's list of words, which may grow, as a column and
-- a query parameter.
import Std (Json, List, Option, Spelling, Sql, Text)
import Std.Http (Hole, Path)
import Std.Sql.Clash (CantHold)
import Std.Sql.Unheld (WordOfAnother)

-- begin column
--| What became of a refund. The payment company may add words to these.
@[json, json.names "snake_case"]
type Status = | Pending | Succeeded | @[json.other] Other (word: Text)

def Status.spelling: Spelling.Open Status := Json.openSpelling Other cases

instance Status.stored: Sql.Stored Status := Status.spelling.stored

--| In the migration: `status text not null`, with no check that lists the words.
@[sql]
type Refund = { id: Text, status: Status }

type Desk = { refunds: List Refund }

def Refunds.table: Sql.Table Desk Refund := Sql.table .refunds (key := .id)

def Paths.refunds: Path (Option Status) := Path.from "refunds" |> .query (Hole.openSpelled "status" Status.spelling)
-- end column

-- begin refused
test "any word is stored, but `Pending` isn't written as another word" :=
  ["pending", "under_review"].map Status.spelling.read == [Pending, Other "under_review"]
    ∧ (Refunds.table.insert { id = "rf_1", status = Other "under_review" }).refused == None
    ∧ (Refunds.table.insert { id = "rf_1", status = Other "pending" }).refused
      == Some (CantHold "refunds" "status" (WordOfAnother "pending"))
-- end refused

test "a query parameter" :=
  Paths.refunds.link (Some Pending) == "/refunds?status=pending"
    ∧ Paths.refunds.parse "/refunds?status=under_review" == Some (Some (Other "under_review"))
