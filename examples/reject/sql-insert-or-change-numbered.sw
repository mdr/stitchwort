-- expect-error: E-AUTO-FALSE
-- A table whose keys the database makes takes no `insertOrChange`: a row there
-- has its number already, and a new one is given its number by the database.
-- It is refused before anything is sent, whatever the row.
import Std (List, Nat, Option, Sql, Text, byDecision)

@[sql]
type Order = { id: Nat, cake: Text }

type Bakery = { orders: List Order }

def Orders.table: Sql.Table Bakery Order := Sql.table .orders (key := .id) |> .withMade .id

theorem saved: ((Orders.table.insertOrChange { id = 1, cake = "lemon" }).refused == None) = True := byDecision
