-- SW-7788, stage 3: the Sql library's columns written as fields. A probe
-- with a cut-down copy of `Std.Sql`'s types (`Std.Sql` itself is not
-- changed): a column is a `FieldOf row a`, never declared, and the name a
-- database gives it is the field's own unless the table says otherwise.
namespace SqlColumns

import Std (FieldOf, List, Nat, Option, Text, auto)

-- The library, cut down ------------------------------------------------

--| What a value is sent as. (`Std.Sql.Stored`, cut down to its text.)
interface Sent (a: Type) = { text: a → Text }

instance Sent.ofText: Sent Text := { text = x => "'${x}'" }
instance Sent.ofNat: Sent Nat := { text = x => "${x}" }

--| A table: its name, and the columns whose name in the database isn't
--| the field's, by the field's place.
type Table (row: Type) = { name: Text, renamed: List (Nat, Text) := [] }

--| A column is a record's own field: `.owner`, not `.weight.grams`.
def Table.column (table: Table row) (field: FieldOf row a) [auto plain: field.steps.length = 1]: Text :=
  match field.steps with | [step, .._] => (table.renamed.lookup step.place).getOrElse step.name

--| A test of one value: what a column is compared with.
type Test (a: Type) = { holds: a → Bool, sql: Text → Text }

def Test.is [auto sent: Sent a] [auto eq: DecEq a] (x: a): Test a :=
  { holds = y => y == x, sql = column => "\"${column}\" = ${sent.text x}" }

def Test.atLeast (x: Nat): Test Nat := { holds = y => x ≤ y, sql = column => "\"${column}\" >= ${x}" }

type Query (row: Type) = {
  table: Table row,
  conditions: List Text,
  order: List Text,
  keeps: row → Bool
}

def Table.all (table: Table row): Query row := { table, conditions = [], order = [], keeps = r => True }

--| Reading 1: the column, then the test of it.
def Query.where (query: Query row) (field: FieldOf row a)
    [auto plain: field.steps.length = 1] (check: Test a):
    Query row :=
  { query |
    conditions = query.conditions ++ [check.sql (query.table.column field)],
    keeps = r => query.keeps r && check.holds (field.get r)
  }

--| Reading 2: one word for the commonest test.
def Query.whereIs [auto sent: Sent a] [auto eq: DecEq a] (query: Query row) (field: FieldOf row a)
    [auto plain: field.steps.length = 1] (x: a):
    Query row :=
  query.where field (Test.is x)

def Query.orderBy (query: Query row) (field: FieldOf row a) [auto plain: field.steps.length = 1]: Query row :=
  { query | order = query.order ++ ["\"${query.table.column field}\""] }

def Query.text (query: Query row): Text :=
  "select * from \"${query.table.name}\""
    ++ (if query.conditions.isEmpty then "" else " where " ++ Text.joinWith query.conditions " and ")
    ++ (if query.order.isEmpty then "" else " order by " ++ Text.joinWith query.order ", ")

def Query.run (query: Query row) (rows: List row): List row := rows.filter query.keeps

--| A change to one column, for `update … set`.
type Change (row: Type) = { apply: row → row }

def Change.to (field: FieldOf row a) (x: a): Change row := { apply = r => field.put r x }

-- The parcel service ---------------------------------------------------

type Parcel = { id: Nat, tracking: Text, owner: Text, grams: Nat }

-- Before, one line per column (examples/accept/sql-parcels.sw):
--   def Parcels.id: Sql.Column Parcel Nat := { name = "id", get = .id, put = r x => { r | id = x } }
--   def Parcels.owner: Sql.Column Parcel Text := { name = "owner", get = .owner, put = r x => { r | owner = x } }
--   … and so on for each of the six, then for each other table.
-- After: none. The one column named differently in the database is said
-- where the table is (`grams` is place 3).
def Parcels.table: Table Parcel := { name = "parcels", renamed = [(3, "weight_g")] }

def ownedBy (owner: Text): Query Parcel :=
  Parcels.table.all |> .where (.owner) (Test.is owner) |> .where (.grams) (Test.atLeast 100) |> .orderBy (.id)

def ownedBy' (owner: Text): Query Parcel := Parcels.table.all |> .whereIs (.owner) owner |> .orderBy (.id)

def parcels: List Parcel := [
  { id = 2, tracking = "B", owner = "ada", grams = 500 },
  { id = 1, tracking = "A", owner = "bob", grams = 900 },
  { id = 3, tracking = "C", owner = "ada", grams = 50 }
]

test "what is sent names the columns, the renamed one by the table's name" :=
  (ownedBy "ada").text == "select * from \"parcels\" where \"owner\" = 'ada' and \"weight_g\" >= 100 order by \"id\""

test "and what it means reads the same fields" := ((ownedBy "ada").run parcels).map .id == [2]

test "one word for the commonest test" :=
  (ownedBy' "bob").text == "select * from \"parcels\" where \"owner\" = 'bob' order by \"id\""

test "a change replaces the field it names" :=
  ((Change.to (.owner) "eve": Change Parcel).apply { id = 1, tracking = "A", owner = "bob", grams = 9 }).owner == "eve"
