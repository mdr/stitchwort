-- database-approaches.md, approach 3: a query is a value built with pipes.
-- It has two readings: the text that would be sent, and what it means on a
-- model of the database (a pure function). The same value is run by the
-- pretend database here and would be sent by the client.
--
--   $ stitchwort test pipes.sw
namespace Probe

import Std (Bool, DecEq, List, Nat, Option, Ord, Result, Text)

-- Part 1: what would be the library

type Value = | Null | Written (text: Text)

interface Column (a: Type) = { write: a → Value }

instance textColumn: Column Text := { write = text => Written text }
instance natColumn: Column Nat := { write = n => Written "${n}" }
instance boolColumn: Column Bool := { write = flag => Written (if flag then "true" else "false") }

--| A column of a table whose rows are `row`: its name, and how to read and
--| replace it in a row of the model.
type Col (row: Type) (a: Type) = {
  table: Text,
  name: Text,
  get: row → a,
  put: row → a → row
}

def Col.sql (col: Col row a): Text := "${col.table}.${col.name}"

--| A condition on a row. Its truth is three-valued, as SQL's is: `None` is
--| "unknown", which a comparison with a null gives.
type Cond (row: Type) = {
  sql: Text,
  values: List Value,
  truth: row → Option Bool
}

--| Whether a row passes: only when the condition is true. Unknown is dropped.
def Cond.holds (cond: Cond row) (r: row): Bool := match cond.truth r with
  | Some True => True
  | _ => False

def Col.is [auto column: Column a] [auto eq: DecEq a] (col: Col row a) (x: a): Cond row :=
  { sql = "${col.sql} = ?", values = [column.write x], truth = r => Some (col.get r == x) }

--| Equality on a column that may be null: unknown on a null row.
def Col.isSome [auto column: Column a] [auto eq: DecEq a] (col: Col row (Option a)) (x: a): Cond row :=
  { sql = "${col.sql} = ?", values = [column.write x], truth = r => (col.get r).map (y => y == x) }

def Col.atLeast (col: Col row Nat) (x: Nat): Cond row :=
  { sql = "${col.sql} >= ?", values = [Written "${x}"], truth = r => Some (x ≤ col.get r) }

def Cond.not (cond: Cond row): Cond row :=
  { sql = "not (${cond.sql})", values = cond.values, truth = r => (cond.truth r).map (t => !t) }

type Clash = | Taken (constraint: Text) | Missing (constraint: Text)

--| A table of a database modelled as `db`. A unique key is the test "these
--| two rows have the same key"; a reference is the test "the row this one
--| points at is there".
type Table (db: Type) (row: Type) = {
  name: Text,
  columns: List Text,
  rows: db → List row,
  put: db → List row → db,
  write: row → List Value,
  unique: List (Text, row → row → Bool),
  references: List (Text, db → row → Bool)
}

--| A query: what is sent, and what it means on the model. The model's list
--| has an order; the database promises that order only after `orderBy`.
type Query (db: Type) (row: Type) = {
  select: List Text,
  from: Text,
  conds: List Text,
  group: List Text,
  order: List Text,
  values: List Value,
  run: db → List row
}

def Table.all (table: Table db row): Query db row := {
  select = table.columns.map (c => "${table.name}.${c}"),
  from = table.name,
  conds = [],
  group = [],
  order = [],
  values = [],
  run = table.rows
}

def Query.where (query: Query db row) (cond: Cond row): Query db row := { query |
  conds = query.conds ++ [cond.sql],
  values = query.values ++ cond.values,
  run = db => (query.run db).filter cond.holds
}

def Query.orderBy [auto ord: Ord k] (query: Query db row) (col: Col row k): Query db row :=
  { query | order = query.order ++ [col.sql], run = db => (query.run db).sortOn col.get }

--| Rows of both sides whose keys are equal. The left key may be null, and a
--| null equals nothing, as in SQL.
def Query.join [auto eq: DecEq k] (query: Query db a) (table: Table db b) (mine: Col a (Option k)) (theirs: Col b k):
    Query db (a, b) :=
  { query |
    select = query.select ++ table.columns.map (c => "${table.name}.${c}"),
    from = "${query.from} join ${table.name} on ${mine.sql} = ${theirs.sql}",
    run = db =>
      (query.run db).flatMap (left =>
        ((table.rows db).filter (right => mine.get left == Some (theirs.get right))).map (right => (left, right)))
  }

--| Every left row, with each right row of the same key, or once with `None`.
def Query.leftJoin [auto eq: DecEq k] (query: Query db a) (table: Table db b)
    (mine: Col a (Option k)) (theirs: Col b k):
    Query db (a, Option b) :=
  { query |
    select = query.select ++ table.columns.map (c => "${table.name}.${c}"),
    from = "${query.from} left join ${table.name} on ${mine.sql} = ${theirs.sql}",
    run = db =>
      (query.run db).flatMap (left =>
        match (table.rows db).filter (right => mine.get left == Some (theirs.get right)) with
          | [] => [(left, None)]
          | found => found.map (right => (left, Some right)))
  }

--| One row a key, with the sum of `amount` over the rows of that key, in the
--| key's order.
def Query.totalBy [auto ord: Ord k] (query: Query db row) (key: Col row k) (amount: Col row Nat): Query db (k, Nat) :=
  { query |
    select = [key.sql, "sum(${amount.sql})"],
    group = [key.sql],
    order = [key.sql],
    run = db =>
      let rows := query.run db
      ((rows.map key.get).sort.dedupAdjacent).map (k => (k, (rows.filter (r => key.get r == k)).sumBy amount.get))
  }

def Query.text (query: Query db row): Text :=
  let wheres := if query.conds.isEmpty then "" else " where ${query.conds.joinWith " and "}"
  let groups := if query.group.isEmpty then "" else " group by ${query.group.joinWith ", "}"
  let orders := if query.order.isEmpty then "" else " order by ${query.order.joinWith ", "}"
  "select ${query.select.joinWith ", "} from ${query.from}${wheres}${groups}${orders}"

--| A write, or several that are saved together or not at all: the statements
--| sent in one transaction, and what they do to the model.
type Write (db: Type) = {
  statements: List (Text, List Value),
  apply: db → Result db Clash
}

def Table.insert (table: Table db row) (new: row): Write db := {
  statements = [
    (
      "insert into ${table.name} (${table.columns.joinWith ", "}) values (${(table.columns.map (c => "?")).joinWith ", "})",
      table.write new
    )
  ],
  apply = db =>
    match table.unique.find (key => (table.rows db).any (old => key.snd old new)) with
      | Some key => Err (Taken key.fst)
      | None =>
        match table.references.find (reference => !(reference.snd db new)) with
          | Some reference => Err (Missing reference.fst)
          | None => Ok (table.put db (table.rows db ++ [new]))
}

--| Set one column on the rows a condition is true of.
def Table.set [auto column: Column a] (table: Table db row) (col: Col row a) (x: a) (cond: Cond row): Write db := {
  statements = [("update ${table.name} set ${col.name} = ? where ${cond.sql}", [column.write x, ..cond.values])],
  apply = db => Ok (table.put db ((table.rows db).map (r => if cond.holds r then col.put r x else r)))
}

--| Both writes, in one transaction: if the second is refused, the first is not saved.
def Write.then (first second: Write db): Write db :=
  { statements = first.statements ++ second.statements, apply = db => (first.apply db).flatMap second.apply }

--| Every row a filtered query gives, on any database, makes the condition
--| true and was a row of the query before.
theorem Query.whereSound ∀ (query: Query db row) (cond: Cond row) (state: db) (r: row)
    (found: r ∈ (query.where cond).run state):
    (r ∈ query.run state) ∧ (cond.holds r = True) :=
  List.memFilter (query.run state) cond.holds found

--| A row that passes `col.is x` holds `x` in that column.
theorem Col.isSound ∀ [auto column: Column a] [auto eq: DecEq a] (col: Col row a) (x: a) (r: row)
    (passes: (col.is x).holds r = True):
    col.get r = x :=
  match same: col.get r == x with | True => DecEq.sound same

-- Part 2: what the service's author writes

type Parcel = {
  id: Nat,
  tracking: Text,
  owner: Text,
  grams: Nat,
  courier: Option Nat,
  delivered: Bool
}
type Courier = { id: Nat, name: Text }
type Event = { parcel: Nat, kind: Text }
type Depot = {
  parcels: List Parcel,
  couriers: List Courier,
  events: List Event
}

def Parcels.id: Col Parcel Nat := { table = "parcels", name = "id", get = .id, put = r x => { r | id = x } }
def Parcels.tracking: Col Parcel Text :=
  { table = "parcels", name = "tracking", get = .tracking, put = r x => { r | tracking = x } }
def Parcels.owner: Col Parcel Text :=
  { table = "parcels", name = "owner", get = .owner, put = r x => { r | owner = x } }
def Parcels.grams: Col Parcel Nat := { table = "parcels", name = "grams", get = .grams, put = r x => { r | grams = x } }
def Parcels.courier: Col Parcel (Option Nat) :=
  { table = "parcels", name = "courier", get = .courier, put = r x => { r | courier = x } }
def Parcels.delivered: Col Parcel Bool :=
  { table = "parcels", name = "delivered", get = .delivered, put = r x => { r | delivered = x } }
def Couriers.id: Col Courier Nat := { table = "couriers", name = "id", get = .id, put = r x => { r | id = x } }

def Couriers.table: Table Depot Courier := {
  name = "couriers",
  columns = ["id", "name"],
  rows = .couriers,
  put = depot rows => { depot | couriers = rows },
  write = c => [Written "${c.id}", Written c.name],
  unique = [("couriers_pkey", a b => a.id == b.id)],
  references = []
}

def Parcels.table: Table Depot Parcel := {
  name = "parcels",
  columns = ["id", "tracking", "owner", "grams", "courier", "delivered"],
  rows = .parcels,
  put = depot rows => { depot | parcels = rows },
  write = p =>
    [
      Written "${p.id}",
      Written p.tracking,
      Written p.owner,
      Written "${p.grams}",
      match p.courier with
        | Some c => Written "${c}"
        | None => Null,
      boolColumn.write p.delivered
    ],
  unique = [("parcels_pkey", a b => a.id == b.id), ("parcels_tracking_key", a b => a.tracking == b.tracking)],
  references = [
    (
      "parcels_courier_fkey",
      depot p =>
        match p.courier with
          | Some c => depot.couriers.any (courier => courier.id == c)
          | None => True
    )
  ]
}

def Events.table: Table Depot Event := {
  name = "events",
  columns = ["parcel", "kind"],
  rows = .events,
  put = depot rows => { depot | events = rows },
  write = e => [Written "${e.parcel}", Written e.kind],
  unique = [],
  references = [("events_parcel_fkey", depot e => depot.parcels.any (p => p.id == e.parcel))]
}

def parcelById (id: Nat): Query Depot Parcel := Parcels.table.all |> .where (Parcels.id.is id)

def parcelsOf (owner: Text) (atLeast: Nat): Query Depot Parcel :=
  Parcels.table.all
    |> .where (Parcels.owner.is owner)
    |> .where (Parcels.grams.atLeast atLeast)
    |> .orderBy Parcels.grams

def carried: Query Depot (Parcel, Courier) := Parcels.table.all |> .join Couriers.table Parcels.courier Couriers.id

def everyParcel: Query Depot (Parcel, Option Courier) :=
  Parcels.table.all |> .leftJoin Couriers.table Parcels.courier Couriers.id

def gramsByOwner: Query Depot (Text, Nat) := Parcels.table.all |> .totalBy Parcels.owner Parcels.grams

--| "An owner's parcels" as plain list code: what a reader would call the meaning.
def Depot.ownedBy (depot: Depot) (owner: Text): List Parcel := depot.parcels.filter (p => p.owner == owner)

--| The query built with pipes means the plain function, on every database.
theorem ownedByIsTheQuery ∀ (owner: Text) (depot: Depot):
    (Parcels.table.all |> .where (Parcels.owner.is owner)).run depot = depot.ownedBy owner :=
  List.filterCong depot.parcels (Parcels.owner.is owner).holds (p => p.owner == owner) (p => cases)

def book (parcel: Parcel): Write Depot := Parcels.table.insert parcel

def deliver (id: Nat): Write Depot :=
  Parcels.table.set Parcels.delivered True (Parcels.id.is id)
    |> .then (Events.table.insert { parcel = id, kind = "delivered" })

--| What an owner is shown is theirs: on any database, every parcel the
--| filter gives has that owner.
theorem parcelsOfOwner ∀ (owner: Text) (depot: Depot) (parcel: Parcel)
    (found: parcel ∈ (Parcels.table.all |> .where (Parcels.owner.is owner)).run depot):
    parcel.owner = owner :=
  Col.isSound Parcels.owner owner parcel
    (Query.whereSound Parcels.table.all (Parcels.owner.is owner) depot parcel found).right

-- The pretend database and the tests

def depot: Depot := {
  parcels = [
    { id = 1, tracking = "SW1", owner = "ada", grams = 1200, courier = Some 7, delivered = False },
    { id = 2, tracking = "SW2", owner = "ada", grams = 20, courier = None, delivered = False },
    { id = 3, tracking = "SW3", owner = "bob", grams = 500, courier = Some 7, delivered = False }
  ],
  couriers = [{ id = 7, name = "Swift" }, { id = 8, name = "Hare" }],
  events = []
}

test "1 a parcel by id" := ((parcelById 3).run depot).map .tracking == ["SW3"]

test "2 an owner's parcels over a weight, in order" := ((parcelsOf "ada" 10).run depot).map .tracking == ["SW2", "SW1"]

test "2 what is sent" :=
  (parcelsOf "ada" 10).text
    == "select parcels.id, parcels.tracking, parcels.owner, parcels.grams, parcels.courier, parcels.delivered from parcels where parcels.owner = ? and parcels.grams >= ? order by parcels.grams"

test "3 parcels with their courier" :=
  (carried.run depot).map (pair => (pair.fst.tracking, pair.snd.name)) == [("SW1", "Swift"), ("SW3", "Swift")]

test "4 every parcel, with its courier if it has one" :=
  (everyParcel.run depot).map (pair => (pair.fst.tracking, pair.snd.map .name))
    == [("SW1", Some "Swift"), ("SW2", None), ("SW3", Some "Swift")]

test "5 grams by owner" := gramsByOwner.run depot == [("ada", 1220), ("bob", 500)]

test "5 what is sent" :=
  gramsByOwner.text
    == "select parcels.owner, sum(parcels.grams) from parcels group by parcels.owner order by parcels.owner"

test "6 a tracking code already taken is a value" :=
  ((book { id = 4, tracking = "SW1", owner = "cy", grams = 5, courier = None, delivered = False }).apply depot).map
    (d => d.parcels.length)
    == Err (Taken "parcels_tracking_key")

test "6 a courier that isn't there" :=
  ((book { id = 4, tracking = "SW4", owner = "cy", grams = 5, courier = Some 9, delivered = False }).apply depot).map
    (d => d.parcels.length)
    == Err (Missing "parcels_courier_fkey")

test "7 delivered, with its event" :=
  ((deliver 2).apply depot).map (d => (d.parcels.filter .delivered |> .map .id, d.events.length)) == Ok ([2], 1)

test "7 both or neither: no such parcel, so no event and nothing saved" :=
  ((deliver 9).apply depot).map (d => d.events.length) == Err (Missing "events_parcel_fkey")

test "a null row passes neither a condition nor its opposite" :=
  let with7 := Parcels.courier.isSome 7
  ((Parcels.table.all |> .where with7).run depot).length + ((Parcels.table.all |> .where with7.not).run depot).length
    == 2
