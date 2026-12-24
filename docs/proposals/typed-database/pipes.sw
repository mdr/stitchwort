-- Experiment for typed-database.md, design C: a query built with pipes. It has
-- two readings, the text that would be sent and what it means on a model of
-- the database, so the same value is run by the fake and by the client.
namespace Probe

import Std (Bool, DecEq, List, Nat, Option, Text)

type Value = | Null | Written (text: Text)

interface Column (a: Type) = { write: a → Value }

instance textColumn: Column Text := { write = text => Written text }
instance natColumn: Column Nat := { write = n => Written "${n}" }

--| A column of a table whose rows are `row`.
type Col (row: Type) (a: Type) = { table: Text, name: Text, get: row → a }

--| A condition on a row: its SQL with `?` places, the values, and what it means.
type Cond (row: Type) = { sql: Text, values: List Value, holds: row → Bool }

def Col.is [auto column: Column a] [auto eq: DecEq a] (col: Col row a) (x: a): Cond row :=
  { sql = "${col.table}.${col.name} = ?", values = [column.write x], holds = r => col.get r == x }

def Col.atLeast (col: Col row Nat) (x: Nat): Cond row :=
  { sql = "${col.table}.${col.name} >= ?", values = [Written "${x}"], holds = r => x ≤ col.get r }

--| A table of a database modelled as `db`.
type Table (db: Type) (row: Type) = {
  name: Text,
  columns: List Text,
  rows: db → List row
}

--| A query: what is sent, and what it means on the model.
type Query (db: Type) (row: Type) = {
  select: List Text,
  from: Text,
  conds: List Text,
  values: List Value,
  run: db → List row
}

def Table.all (table: Table db row): Query db row := {
  select = table.columns.map (c => "${table.name}.${c}"),
  from = table.name,
  conds = [],
  values = [],
  run = table.rows
}

def Query.where (query: Query db row) (cond: Cond row): Query db row := { query |
  conds = query.conds ++ [cond.sql],
  values = query.values ++ cond.values,
  run = db => (query.run db).filter cond.holds
}

def Cond.first (cond: Cond a): Cond (a, b) :=
  { sql = cond.sql, values = cond.values, holds = pair => cond.holds pair.fst }

def Query.join [auto eq: DecEq k] (query: Query db a) (table: Table db b) (mine: Col a k) (theirs: Col b k):
    Query db (a, b) :=
  {
    select = query.select ++ table.columns.map (c => "${table.name}.${c}"),
    from = "${query.from} join ${table.name} on ${mine.table}.${mine.name} = ${theirs.table}.${theirs.name}",
    conds = query.conds,
    values = query.values,
    run = db =>
      (query.run db).flatMap (left =>
        ((table.rows db).filter (right => mine.get left == theirs.get right)).map (right => (left, right)))
  }

def Query.text (query: Query db row): Text :=
  let base := "select ${query.select.joinWith ", "} from ${query.from}"
  if query.conds.isEmpty then base else "${base} where ${query.conds.joinWith " and "}"

-- The service's part

type Parcel = { id: Nat, owner: Text, grams: Nat, courier: Nat }
type Courier = { id: Nat, name: Text }
type Depot = { parcels: List Parcel, couriers: List Courier }

def Parcels.table: Table Depot Parcel :=
  { name = "parcels", columns = ["id", "owner", "grams", "courier"], rows = .parcels }
def Parcels.owner: Col Parcel Text := { table = "parcels", name = "owner", get = .owner }
def Parcels.grams: Col Parcel Nat := { table = "parcels", name = "grams", get = .grams }
def Parcels.courier: Col Parcel Nat := { table = "parcels", name = "courier", get = .courier }
def Couriers.table: Table Depot Courier := { name = "couriers", columns = ["id", "name"], rows = .couriers }
def Couriers.id: Col Courier Nat := { table = "couriers", name = "id", get = .id }

def heavyOf (owner: Text): Query Depot (Parcel, Courier) :=
  Parcels.table.all
    |> .where (Parcels.owner.is owner)
    |> .where (Parcels.grams.atLeast 1000)
    |> .join Couriers.table Parcels.courier Couriers.id

def depot: Depot := {
  parcels = [{ id = 1, owner = "ada", grams = 1200, courier = 7 }, { id = 2, owner = "ada", grams = 20, courier = 7 }],
  couriers = [{ id = 7, name = "Swift" }]
}

test "what is sent" :=
  (heavyOf "ada").text
    == "select parcels.id, parcels.owner, parcels.grams, parcels.courier, couriers.id, couriers.name from parcels join couriers on parcels.courier = couriers.id where parcels.owner = ? and parcels.grams >= ?"

test "what it means on the model" :=
  ((heavyOf "ada").run depot).map (pair => (pair.fst.id, pair.snd.name)) == [(1, "Swift")]

--| Every row a filtered query gives, on any database, satisfies the condition
--| and was a row of the query before.
theorem Query.whereSound ∀ (query: Query db row) (cond: Cond row) (depot: db) (r: row)
    (found: r ∈ (query.where cond).run depot):
    (r ∈ query.run depot) ∧ (cond.holds r = True) :=
  List.memFilter (query.run depot) cond.holds found

--| Filtering doesn't change the statement's shape: only a condition and its values are added.
theorem Query.whereFrom ∀ (query: Query db row) (cond: Cond row): (query.where cond).from = query.from := byComputing
