-- SW-8021: every place Std.Sql takes a column, with a field in its place.
-- A cut-down model of the library's types; what is tried is whether each
-- place gives the section a type to be a field of.
namespace Places

import Std (DecEq, FieldOf, List, Nat, Option, Text, auto, Bool)

type Column (row: Type) (a: Type) = {
  name: Text,
  get: row → a,
  put: row → a → row
}

--| The one place a field becomes a column: its name is the field's.
def column (field: FieldOf row a): Column row a :=
  { name = Text.joinWith (field.steps.map .name) ".", get = field.get, put = field.put }

type Field (row: Type) = { name: Text, write: row → Text }
interface Sent (a: Type) = { text: a → Text }
instance Sent.ofText: Sent Text := { text = x => "'${x}'" }
instance Sent.ofNat: Sent Nat := { text = x => "${x}" }
instance Sent.ofOption [auto sent: Sent a]: Sent (Option a) := {
  text = match
    | Some y => sent.text y
    | None => "null"
}

def field [auto sent: Sent a] (of: FieldOf row a): Field row :=
  { name = (column of).name, write = r => sent.text (of.get r) }

-- shape
type Shape (row: Type) (f: Type) = { fields: List (Field row), again: row → f }
def Shape.of (make: f): Shape row f := { fields = [], again = r => make }
def Shape.with [auto sent: Sent a] (shape: Shape row (a → f)) (next: FieldOf row a): Shape row f :=
  { fields = shape.fields ++ [field next], again = r => shape.again r (next.get r) }

-- conditions: a test of one value, read against a field in one place
type Condition (row: Type) = { text: Text, holds: row → Bool }
type Test (a: Type) = { holds: a → Bool, sql: Text → Text }
def is [auto sent: Sent a] [auto eq: DecEq a] (x: a): Test a :=
  { holds = y => y == x, sql = name => "\"${name}\" = ${sent.text x}" }
def Test.of (check: Test a) (of: FieldOf row a): Condition row :=
  { text = check.sql (column of).name, holds = r => check.holds (of.get r) }

type Unique (row: Type) = { fields: List (Field row) }
def unique [auto sent: Sent a] (of: FieldOf row a): Unique row := { fields = [field of] }

type Change (row: Type) = { name: Text, apply: row → row }
def to (of: FieldOf row a) (x: a): Change row := { name = (column of).name, apply = r => of.put r x }

type Link (db: Type) (from: Type) (to: Type) = {
  table: Text,
  column: Field from,
  rows: db → List from,
  target: Text,
  key: Field to,
  targetRows: db → List to
}

type Table (db: Type) (row: Type) = {
  name: Text,
  shape: Shape row row,
  whole: ∀ (r: row) => shape.again r = r,
  key: Unique row,
  unique: List (Unique row) := [],
  made: Option (FieldOf row Nat) := None,
  rows: db → List row
}

type Query (db: Type) (row: Type) = {
  table: Text,
  conditions: List Text,
  order: List Text,
  rows: db → List row
}
def Table.all (table: Table db row): Query db row :=
  { table = table.name, conditions = [], order = [], rows = table.rows }
def Query.where (query: Query db row) (of: FieldOf row a) (check: Test a): Query db row :=
  let condition := check.of of
  { query |
    conditions = query.conditions ++ [condition.text],
    rows = state => (query.rows state).filter condition.holds
  }
def Query.whereIs [auto sent: Sent a] [auto eq: DecEq a] (query: Query db row) (of: FieldOf row a) (x: a):
    Query db row :=
  query.where of (is x)

-- orders and expressions
type Expr (row: Type) (a: Type) = { text: Text, get: row → a }
type Joined (a: Type) (b: Type) = { left: a, right: b }
def ofLeft (of: FieldOf row a): Expr (Joined row other) a :=
  { text = "l.\"${(column of).name}\"", get = j => of.get j.left }
def ifAny (of: FieldOf row a): Expr (Joined other (Option row)) (Option a) :=
  { text = "r.\"${(column of).name}\"", get = j => j.right.map of.get }
type Order (row: Type) = { text: Text }
def Expr.ascending (expr: Expr row a): Order row := { text = expr.text }
def Expr.descending (expr: Expr row a): Order row := { text = expr.text ++ " desc" }
def descending (of: FieldOf row a): Order row := { text = "\"${(column of).name}\" desc" }
def Query.orderBy (query: Query db row) (of: FieldOf row a): Query db row :=
  { query | order = query.order ++ ["\"${(column of).name}\""] }
def Query.orderByThe (query: Query db row) (order: Order row): Query db row :=
  { query | order = query.order ++ [order.text] }
def Query.join (left: Query db a) (right: Query db b) (leftKey: FieldOf a k) (rightKey: FieldOf b k):
    Query db (Joined a b) :=
  {
    table = "${left.table} join ${right.table} on ${(column leftKey).name} = ${(column rightKey).name}",
    conditions = [],
    order = [],
    rows = state => (left.rows state).flatMap (l => (right.rows state).map (r => { left = l, right = r }))
  }
type Total (row: Type) = { text: Text }
def sum (of: FieldOf row Nat): Total row := { text = "sum(\"${(column of).name}\")" }
def Query.groupBy (query: Query db row) (key: FieldOf row k) (total: Total row): Text :=
  "select \"${(column key).name}\", ${total.text} from ${query.table} group by 1"

theorem isSound ∀ [auto sent: Sent a] [auto eq: DecEq a] (of: FieldOf row a) (x: a) (r: row)
    (holds: ((is x).of of).holds r = True):
    of.get r = x :=
  DecEq.sound holds

-- The parcel service ---------------------------------------------------

type Parcel = {
  id: Nat,
  tracking: Text,
  owner: Text,
  grams: Nat,
  courier: Option Nat
}
type Courier = { id: Nat, name: Text }
type Depot = { parcels: List Parcel, couriers: List Courier }

def Depot.carriedBy: Link Depot Parcel Courier := {
  table = "parcels",
  column = field (.courier),
  rows = .parcels,
  target = "couriers",
  key = field (.id),
  targetRows = .couriers
}

def Couriers.table: Table Depot Courier := {
  name = "couriers",
  shape = Shape.of ((id: Nat) (name: Text) => { id, name }) |> .with (.id) |> .with (.name),
  whole = courier => byComputing,
  key = unique (.id),
  rows = .couriers
}

def Parcels.table: Table Depot Parcel := {
  name = "parcels",
  shape = Shape.of ((id: Nat) (tracking owner: Text) (grams: Nat) (courier: Option Nat) =>
    { id, tracking, owner, grams, courier })
    |> .with (.id)
    |> .with (.tracking)
    |> .with (.owner)
    |> .with (.grams)
    |> .with (.courier),
  whole = parcel => byComputing,
  key = unique (.id),
  unique = [unique (.tracking)],
  made = Some (.id),
  rows = .parcels
}

def parcelsOf (owner: Text): Query Depot Parcel := Parcels.table.all |> .where (.owner) (is owner) |> .orderBy (.grams)
def heaviest (owner: Text): Query Depot Parcel :=
  Parcels.table.all |> .whereIs (.owner) owner |> .orderByThe (descending (.grams))
def carriedBy (courier: Nat): Query Depot Parcel := Parcels.table.all |> .whereIs (.courier) (Some courier)
def gramsByCourier: Text := Parcels.table.all.groupBy (.courier) (sum (.grams))
def changes: List (Change Parcel) := [to (.owner) "eve", to (.grams) 3]
def withCouriers: Query Depot (Joined Courier Parcel) :=
  Couriers.table.all.join Parcels.table.all (.id) (.id) |> .orderByThe (ofLeft (.name)).ascending

theorem ownedSound ∀ (owner: Text) (parcel: Parcel)
    (holds: ((is owner).of (.owner)).holds parcel = True):
    parcel.owner = owner :=
  isSound (.owner) owner parcel holds

test "the texts" :=
  (parcelsOf "ada").conditions == ["\"owner\" = 'ada'"]
    ∧ (parcelsOf "ada").order == ["\"grams\""]
    ∧ (heaviest "a").order == ["\"grams\" desc"]
    ∧ gramsByCourier == "select \"courier\", sum(\"grams\") from parcels group by 1"
    ∧ withCouriers.order == ["l.\"name\""]
    ∧ changes.map .name == ["owner", "grams"]
    ∧ Depot.carriedBy.column.name == "courier"
    ∧ Parcels.table.shape.fields.map .name == ["id", "tracking", "owner", "grams", "courier"]

-- A condition on its own, in a statement and combined with another.
def isNull: Test (Option a) := { holds = .isNone, sql = name => "\"${name}\" is null" }
def Test.not (check: Test a): Test a := { holds = y => !(check.holds y), sql = name => "not (${check.sql name})" }
def Test.on (check: Test a) (of: FieldOf row a): Condition row := check.of of
def Condition.and (first second: Condition row): Condition row :=
  { text = "${first.text} and ${second.text}", holds = r => first.holds r && second.holds r }

def unassigned (id: Nat): Condition Parcel := (is id).on (.id) |> .and (isNull.on (.courier))

theorem openMeans ∀ (parcel: Parcel) (holds: (isNull.on (.courier)).holds parcel = True): parcel.courier = None := cases

def light (most: Nat): Query Depot Parcel := Parcels.table.all |> .where (.courier) isNull |> .where (.id) (is most).not
