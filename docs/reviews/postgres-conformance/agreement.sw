-- Does each statement of `Std.Sql` mean on a real PostgreSQL what it
-- means on the model (SW-7995; the first line of the trust list in
-- docs/proposals/sql-ability.md)? This fills a throwaway database from a
-- model value, sends the statements of queries and writes, reads the
-- answers back through the library's own readers, and compares them with
-- the model's: as bags where no order is promised, by the order's own ties
-- where one is, and for a write the refusal or the whole state afterwards.
-- First a fixed list on two fixed models, then generated models, queries
-- and writes from a seed. `task test:postgres` runs it (agree.sh):
--
--   $ stitchwort run agreement.sw -- PORT DATABASE SEED COUNT
--
-- A difference prints the statement, its values and both answers, and the
-- exit status is 1. The differences already known are the cases named
-- `known: …`: they are printed and counted apart, and don't fail the run.
-- agreement.txt is what it printed against PostgreSQL 18.6 at the defaults.
import Std (
  Bool,
  Clock,
  DecEq,
  ExitStatus,
  IO,
  List,
  Nat,
  Net,
  Option,
  Postgres,
  Random,
  Result,
  Show,
  Sql,
  State,
  Text,
  Throw
)
import Std.Postgres.Ended (Saved, Declined, NotSaved, NobodyKnows)
import Std.Postgres.Failure (StatementRefused)
import Std.Sql.Clash (Taken, Missing, StillUsed, CantHold)

-- The parcel service's tables, as examples/accept/sql-parcels.sw has them.

type Parcel = {
  id: Nat,
  tracking: Text,
  owner: Text,
  grams: Nat,
  courier: Option Nat,
  delivered: Bool
}
type Courier = { id: Nat, name: Text }
type Event = { id: Nat, parcel: Nat, kind: Text }
type Depot = {
  parcels: List Parcel,
  couriers: List Courier,
  events: List Event
}

def Parcels.id: Sql.Column Parcel Nat := { name = "id", get = .id, put = r x => { r | id = x } }
def Parcels.tracking: Sql.Column Parcel Text :=
  { name = "tracking", get = .tracking, put = r x => { r | tracking = x } }
def Parcels.owner: Sql.Column Parcel Text := { name = "owner", get = .owner, put = r x => { r | owner = x } }
def Parcels.grams: Sql.Column Parcel Nat := { name = "grams", get = .grams, put = r x => { r | grams = x } }
def Parcels.courier: Sql.Column Parcel (Option Nat) :=
  { name = "courier", get = .courier, put = r x => { r | courier = x } }
def Parcels.delivered: Sql.Column Parcel Bool :=
  { name = "delivered", get = .delivered, put = r x => { r | delivered = x } }
def Couriers.id: Sql.Column Courier Nat := { name = "id", get = .id, put = r x => { r | id = x } }
def Couriers.name: Sql.Column Courier Text := { name = "name", get = .name, put = r x => { r | name = x } }
def Events.id: Sql.Column Event Nat := { name = "id", get = .id, put = r x => { r | id = x } }
def Events.parcel: Sql.Column Event Nat := { name = "parcel", get = .parcel, put = r x => { r | parcel = x } }
def Events.kind: Sql.Column Event Text := { name = "kind", get = .kind, put = r x => { r | kind = x } }

def Depot.carriedBy: Sql.Link Depot Parcel Courier := {
  table = "parcels",
  column = Parcels.courier.field,
  rows = .parcels,
  target = "couriers",
  key = Couriers.id.field,
  targetRows = .couriers
}

def Depot.eventOf: Sql.Link Depot Event Parcel := {
  table = "events",
  column = Events.parcel.field,
  rows = .events,
  target = "parcels",
  key = Parcels.id.field,
  targetRows = .parcels
}

def Couriers.table: Sql.Table Depot Courier := {
  name = "couriers",
  shape = Sql.Shape.of ((id: Nat) (name: Text) => { id, name }) |> .with Couriers.id |> .with Couriers.name,
  whole = courier => byComputing,
  key = Couriers.id.unique,
  referredBy = [Depot.carriedBy.back],
  rows = .couriers,
  put = depot rows => { depot | couriers = rows },
  stored = depot rows => byComputing
}

def Parcels.table: Sql.Table Depot Parcel := {
  name = "parcels",
  shape = Sql.Shape.of ((id: Nat) (tracking owner: Text) (grams: Nat) (courier: Option Nat) (delivered: Bool) =>
    { id, tracking, owner, grams, courier, delivered })
    |> .with Parcels.id
    |> .with Parcels.tracking
    |> .with Parcels.owner
    |> .with Parcels.grams
    |> .with Parcels.courier
    |> .with Parcels.delivered,
  whole = parcel => byComputing,
  key = Parcels.id.unique,
  unique = [Parcels.tracking.unique],
  references = [Depot.carriedBy.out],
  referredBy = [Depot.eventOf.back],
  rows = .parcels,
  put = depot rows => { depot | parcels = rows },
  stored = depot rows => byComputing
}

def Events.table: Sql.Table Depot Event := {
  name = "events",
  shape = Sql.Shape.of ((id parcel: Nat) (kind: Text) => { id, parcel, kind })
    |> .with Events.id
    |> .with Events.parcel
    |> .with Events.kind,
  whole = event => byComputing,
  key = Events.id.unique,
  references = [Depot.eventOf.out],
  rows = .events,
  put = depot rows => { depot | events = rows },
  stored = depot rows => byComputing
}

def tables: List Text := ["drop table if exists events, parcels, couriers, pairs",
  "create table couriers (id bigint primary key, name text not null)",
  "create table parcels (id bigint primary key, tracking text not null unique, owner text not null, grams bigint not null, courier bigint references couriers (id), delivered boolean not null)",
  "create table events (id bigint primary key, parcel bigint not null references parcels (id), kind text not null)",
  "create table pairs (a bigint primary key, b bigint unique)"]

-- Comparing

--| Whether two lists hold the same things as often, in any order.
def sameBag [auto eq: DecEq a] (found expected: List a): Bool :=
  found.length == expected.length ∧ (found.foldLeft expected (rest x => rest.removeFirst x)).isEmpty

--| Whether everything in `found` is in `within`, as often at least.
def subBag [auto eq: DecEq a] (found within: List a): Bool :=
  (found.foldLeft within (rest x => rest.removeFirst x)).length + found.length == within.length

--| Whether `answer` is the runs in order, each in any order of its own,
--| the last one it reaches perhaps cut short.
def runsAllow [auto eq: DecEq a]: (runs: List (List a)) → (answer: List a) → Bool
  | [], answer => answer.isEmpty
  | [run, ..rest], answer =>
    if run.length ≤ answer.length then sameBag (answer.take run.length) run ∧ runsAllow rest (answer.drop run.length)
    else subBag answer run

--| Rows in order, as runs of rows the order leaves tied.
def runsOf (tied: row → row → Bool) (shown: row → out) (whole: List row): List (List out) :=
  let (runs, _) := whole.foldLeft (([]: List (List out)), (None: Option row)) (soFar r =>
    match soFar with
      | ([run, ..older], Some previous) if tied previous r => ([run ++ [shown r], ..older], Some r)
      | (runs, _) => ([[shown r], ..runs], Some r))
  runs.reverse

--| One statement and how its answer is judged: `None` when the server's
--| answer is one the model allows, or the model's answer and the server's.
type Case = {
  name: Text,
  statement: Sql.Statement,
  expected: Text, -- the model's answer, for when the server gives none
  judge: Postgres.Answer → Option (Text, Text)
}

--| The server's rows, read by a library reader.
def readRows (read: List Sql.Cell → Result a Sql.Unread) (answer: Postgres.Answer): Result (List a) Text :=
  let heading := answer.columns.map (column => (column.name, column.typeNumber))
  Result.traverse answer.rows (values =>
    match Sql.Cell.zip heading values with
      | None => Err "a row and its heading differ in length"
      | Some cells => (read cells).mapError .words)

--| A statement whose rows may come in any order.
def Case.bag [auto eq: DecEq a] [auto show: Show a] (name: Text) (statement: Sql.Statement)
    (read: List Sql.Cell → Result a Sql.Unread) (expected: List a):
    Case :=
  {
    name,
    statement,
    expected = "in any order, ${expected}",
    judge = answer =>
      match readRows read answer with
        | Err why => Some ("${expected}", "not read: ${why}")
        | Ok found => if sameBag found expected then None else Some ("in any order, ${expected}", "${found}")
  }

--| A statement whose rows come in an order: `whole` is the model's rows in
--| it, `tied` says which the order leaves either way round, and `count` is
--| the limit.
def Case.inOrder [auto eq: DecEq out] [auto show: Show out] (name: Text) (statement: Sql.Statement)
    (read: List Sql.Cell → Result out Sql.Unread) (whole: List row) (tied: row → row → Bool)
    (shown: row → out) (count: Option Nat):
    Case :=
  let runs := runsOf tied shown whole
  let length := match count with
    | Some limit => Nat.min limit whole.length
    | None => whole.length
  {
    name,
    statement,
    expected = "the first ${length} of these runs, each in any order: ${runs}",
    judge = answer =>
      match readRows read answer with
        | Err why => Some ("${runs}", "not read: ${why}")
        | Ok found =>
          if found.length == length ∧ runsAllow runs found then None
          else Some ("the first ${length} of these runs, each in any order: ${runs}", "${found}")
  }

-- The library's kinds of select, each as a case. Every use of the names
-- `Sql.Ordered`, `Sql.Sorted`, `Sql.Rows`, `Sql.From` and `Sql.Groups` by
-- the comparing is here.

def ofQuery [auto eq: DecEq a] [auto show: Show a] (name: Text) (state: db) (query: Sql.Query db a): Case :=
  Case.bag name query.statement query.read (query.run state)

def ofRows [auto eq: DecEq a] [auto show: Show a] (name: Text) (state: db) (rows: Sql.Rows db a): Case :=
  Case.bag name rows.statement rows.read (rows.run state)

def ofFrom [auto eq: DecEq a] [auto show: Show a] (name: Text) (state: db) (from: Sql.From db a): Case :=
  ofRows name state from.listed

def ofGroups [auto eq: DecEq (Sql.Group k t)] [auto show: Show (Sql.Group k t)] (name: Text)
    (state: db) (groups: Sql.Groups db k t):
    Case :=
  ofRows name state groups.listed

def ofSorted [auto eq: DecEq out] [auto show: Show out] (name: Text) (state: db) (sorted: Sql.Sorted db row out):
    Case :=
  Case.inOrder name sorted.statement sorted.read
    (sorted.whole state)
    (first second => sorted.rank first == sorted.rank second)
    sorted.shown
    sorted.count

def ofOrdered [auto eq: DecEq a] [auto show: Show a] (name: Text) (state: db) (ordered: Sql.Ordered db a): Case :=
  Case.inOrder name ordered.statement ordered.query.read
    (ordered.whole state)
    (first second => ordered.inOrder first second ∧ ordered.inOrder second first)
    (r => r)
    ordered.count

-- The fixed list: the statements compared by hand when joins, exists and
-- totals were written (SW-7974), on its two models.

def big: Depot := {
  parcels = [
    { id = 1, tracking = "SW1", owner = "ada", grams = 1200, courier = Some 7, delivered = False },
    { id = 2, tracking = "SW2", owner = "ada", grams = 20, courier = None, delivered = True },
    { id = 3, tracking = "SW3", owner = "bob", grams = 500, courier = Some 7, delivered = True },
    { id = 4, tracking = "SW4", owner = "cy", grams = 5, courier = Some 8, delivered = False },
    { id = 5, tracking = "SW5", owner = "bob", grams = 1200, courier = None, delivered = True }
  ],
  couriers = [{ id = 7, name = "Swift" }, { id = 8, name = "Hare" }, { id = 9, name = "Snail" }],
  events = [
    { id = 1, parcel = 2, kind = "delivered" },
    { id = 2, parcel = 3, kind = "sorted" },
    { id = 3, parcel = 3, kind = "delivered" },
    { id = 4, parcel = 5, kind = "delivered" }
  ]
}

def parcels: Sql.Query Depot Parcel := Parcels.table.all
def couriers: Sql.Query Depot Courier := Couriers.table.all
def events: Sql.Query Depot Event := Events.table.all
def ownedBy (owner: Text): Sql.Query Depot Parcel := parcels.where (Parcels.owner.is owner)

def label (id: Nat): Sql.Rows Depot (Text, Text) :=
  parcels.where (Parcels.id.is id)
    |> .join couriers Depot.carriedBy.toTarget
    |> .select
      (Sql.choose ((tracking courier: Text) => (tracking, courier))
        |> .of Parcels.tracking.ofLeft
        |> .of Couriers.name.ofRight)

def loads (total: Sql.Total (Sql.Joined Courier (Option Parcel)) Nat): Sql.Groups Depot Nat Nat :=
  couriers.leftJoin parcels Depot.carriedBy.fromTarget |> .groupBy Couriers.id.ofLeft total

def carried (grams: Nat) (name: Text):
    Sql.Sorted Depot (Sql.Joined Parcel (Option Courier)) (Sql.Joined Parcel (Option Courier)) :=
  parcels.where (Parcels.grams.atLeast grams)
    |> .leftJoin (couriers.where (Couriers.name.is name)) Depot.carriedBy.toTarget
    |> .sortBy Parcels.id.ofLeft.ascending

def fixedOn (state: Depot): List Case := [
  ofRows "a parcel with its courier's name" state (label 1),
  ofRows "and no row while it has none" state (label 2),
  ofSorted "every parcel with its courier if any" state
    (parcels.leftJoin couriers Depot.carriedBy.toTarget |> .sortBy Parcels.id.ofLeft.ascending),
  ofQuery "parcels with no event" state (parcels.whereNone events Depot.eventOf.fromTarget),
  ofSorted "an owner's events, newest first" state
    (events.whereAny (ownedBy "bob") Depot.eventOf.toTarget |> .sortBy Events.id.descending),
  ofSorted "each courier's load, counted" state (loads Parcels.id.ifAny.counted |> .sortBy Sql.byKey.ascending),
  ofSorted "each courier's load, count(*)" state (loads Sql.count |> .sortBy Sql.byKey.ascending),
  ofGroups "owners over a weight" state
    (parcels.groupBy Parcels.owner.expr Parcels.grams.expr.sum |> .having (Sql.atLeast 1000)),
  ofSorted "the three heaviest" state
    (parcels.sortBy Parcels.grams.descending |> .thenBy Parcels.id.ascending |> .limit 3),
  ofSorted "the three heaviest, ties left open" state (parcels.sortBy Parcels.grams.descending |> .limit 1),
  ofRows "an owner still waits" state (ownedBy "ada" |> .where (Parcels.delivered.is False) |> .any),
  ofRows "an owner doesn't" state (ownedBy "bob" |> .where (Parcels.delivered.is False) |> .any),
  ofRows "a sum of no rows" state (ownedBy "zed" |> .total Parcels.grams.expr.sum),
  ofRows "a sum" state (ownedBy "bob" |> .total Parcels.grams.expr.sum),
  ofRows "a sum or zero of no rows" state (ownedBy "zed" |> .total Parcels.grams.expr.sumOrZero),
  ofRows "a count of no rows" state (ownedBy "zed" |> .total Sql.count),
  ofRows "the least of no rows" state (ownedBy "zed" |> .total Parcels.grams.expr.least),
  ofRows "the least" state (ownedBy "ada" |> .total Parcels.grams.expr.least),
  ofRows "the greatest" state (ownedBy "ada" |> .total Parcels.grams.expr.greatest),
  ofSorted "groups by a column with nulls, nulls first" state
    (parcels.groupBy Parcels.courier.expr Sql.count |> .sortBy Sql.byKey.descending),
  ofSorted "by a column with nulls, descending" state
    (parcels.sortBy Parcels.courier.descending
      |> .thenBy Parcels.id.descending
      |> .select (Sql.choose ((id: Nat) => id) |> .of Parcels.id.expr)),
  ofSorted "a left join to a narrowed table" state (carried 10 "Swift"),
  ofSorted "and with every parcel" state (carried 1 "Swift"),
  ofSorted "groups with a bound, by total" state
    (loads Parcels.id.ifAny.counted
      |> .having (Sql.atMost 1)
      |> .sortBy Sql.byTotal.descending
      |> .thenBy Sql.byKey.ascending),
  ofQuery "parcels with no courier there" state (parcels.whereNone couriers Depot.carriedBy.toTarget),
  ofSorted "a table joined to itself" state
    (parcels.join parcels { left = Parcels.grams.field, right = Parcels.grams.field }
      |> .sortBy Parcels.id.ofLeft.ascending
      |> .thenBy Parcels.id.ofRight.descending),
  ofQuery "exists over the same table" state
    (events.whereAny (events.where (Events.kind.is "delivered")) {
      left = Events.id.field,
      right = Events.parcel.field
    }),
  ofSorted "a value of the null side, descending, limited" state
    (parcels.leftJoin couriers Depot.carriedBy.toTarget
      |> .sortBy Couriers.id.ifAny.descending
      |> .thenBy Parcels.id.ofLeft.ascending
      |> .limit 4
      |> .select (Sql.choose ((courier: Option Nat) => courier) |> .of Couriers.id.ifAny)),
  ofOrdered "an owner's parcels over a weight, lightest first" state
    (ownedBy "ada" |> .where (Parcels.grams.atLeast 10) |> .orderBy Parcels.grams |> .thenBy Parcels.id |> .limit 1)
]

def pairs: List (Nat, Option Nat) := [(1, None), (2, Some 1), (3, Some 1), (4, Some 9), (5, None)]

-- `pairs` is not a state its own table allows (`b` is unique there): the
-- hand comparison's rows, kept, in a table of the database without the
-- constraint.
def pairsTables: List Text := ["drop table if exists pairs, sub", "create table pairs (a bigint primary key, b bigint)",
  "create table sub (a bigint primary key, b bigint)",
  "insert into pairs values (1, null), (2, 1), (3, 1), (4, 9), (5, null)", "insert into sub select * from pairs"]

def fixedPairs: List Case :=
  let all := Sql.Example.table.all
  let sub := { Sql.Example.table | name = "sub" }.all
  let a := Sql.Example.a
  let b := Sql.Example.b
  let up: Sql.On (Nat, Option Nat) (Nat, Option Nat) := { left = b.field, right = a.field }
  let down: Sql.On (Nat, Option Nat) (Nat, Option Nat) := { left = a.field, right = b.field }
  [
    ofSorted "pairs: joined to itself" pairs (all.join all up |> .sortBy a.ofLeft.ascending),
    ofSorted "pairs: left-joined to itself, narrowed" pairs
      (all.leftJoin (all.where (a.atMost 1)) up |> .sortBy a.ofLeft.descending),
    ofSorted "pairs: exists over itself" pairs (all.whereAny all down |> .sortBy a.ascending),
    ofSorted "pairs: not exists over itself" pairs (all.whereNone all up |> .sortBy a.ascending),
    ofSorted "pairs: exists, the table called sub" pairs (sub.whereAny sub down |> .sortBy a.ascending),
    ofSorted "pairs: not exists of an exists" pairs (sub.whereNone (sub.whereAny sub down) up |> .sortBy a.ascending),
    ofSorted "pairs: groups by a null key" pairs (all.groupBy b.expr a.expr.sum |> .sortBy Sql.byKey.ascending),
    ofSorted "pairs: sums of nulls, bounded" pairs
      (all.groupBy a.expr b.expr.sum |> .having (Sql.atMost 5) |> .sortBy Sql.byKey.descending),
    ofRows "pairs: nulls aren't counted" pairs (all.total b.expr.counted),
    ofRows "pairs: a sum of only nulls" pairs (all.where b.isNull |> .total b.expr.sum),
    ofSorted "pairs: by a total with nulls, descending, limited" pairs
      (all.groupBy a.expr b.expr.greatest |> .sortBy Sql.byTotal.descending |> .thenBy Sql.byKey.ascending |> .limit 3),
    ofRows "pairs: any of none" pairs (all.where (a.atLeast 99) |> .any),
    ofSorted "pairs: count(*) over a left join" pairs
      (all.leftJoin all down |> .groupBy a.ofLeft Sql.count |> .sortBy Sql.byKey.ascending),
    ofSorted "pairs: counted over a left join" pairs
      (all.leftJoin all down |> .groupBy a.ofLeft a.ifAny.counted |> .sortBy Sql.byKey.ascending)
  ]

-- Generated models, queries and writes

def pick (options: List a) (otherwise: a): {State Nat} a := match options.drop (Random.drawBelow options.length) with
  | [chosen, .._] => chosen
  | [] => otherwise

--| Texts a database may treat specially: quotes, a backslash, letters
--| beyond ASCII, the same word in two cases, the empty text, a leading
--| space, `like`'s wildcards, a comment, a line break.
def texts: List Text := ["ada", "bob", "o'brien", "\"quoted\"", "back\\slash", "naïve", "Ada", "日本", "😀", "", " lead",
  "a%_b", "x; --", "two\nlines"]

def largest: Nat := 9223372036854775807

--| Weights with ties and zero, and none so large that a model's weights
--| could sum past bigint: that sum is a known difference, among `edges`.
def weights: List Nat := [0, 5, 20, 500, 1200, 1200, 576460752303423488]

def courierIds: List Nat := [7, 8, largest]

def newCourier (id: Nat) (name: Text): Courier := { id, name }

def newParcel (id: Nat) (tracking owner: Text) (grams: Nat) (courier: Option Nat) (delivered: Bool): Parcel :=
  { id, tracking, owner, grams, courier, delivered }

def newEvent (id parcel: Nat) (kind: Text): Event := { id, parcel, kind }

--| A depot its tables allow: keys distinct, every reference to a row
--| that is there.
def genDepot (): {State Nat} Depot :=
  let carriers := courierIds.take (Random.drawBelow 4)
  let held := (1 ..= Random.drawBelow 8).map (id =>
    newParcel
      (if id == 6 then largest else id)
      ("T${id}" ++ pick texts "")
      (pick texts "")
      (pick weights 0)
      (if Random.drawChance 3 then None else pick (carriers.map Some) None)
      (Random.drawChance 2))
  let happened :=
    if held.isEmpty then []
    else
      (1 ..= Random.drawBelow 7).map (id =>
        newEvent id (pick (held.map .id) 1) (pick ["delivered", "sorted", "it's \"here\""] ""))
  { parcels = held, couriers = carriers.map (id => newCourier id (pick texts "")), events = happened }

def someIds: List Nat := [0, 1, 2, 3, 5, largest]

def parcelLeaf (depot: Depot): {State Nat} Sql.Condition Parcel := match Random.drawBelow 15 with
  | 0 => Parcels.id.is (pick someIds 1)
  | 1 => Parcels.id.atLeast (pick someIds 1)
  | 2 => Parcels.id.atMost (pick someIds 1)
  | 3 => Parcels.grams.is (pick weights 0)
  | 4 => Parcels.grams.atLeast (pick weights 0)
  | 5 => Parcels.grams.atMost (pick weights 0)
  | 6 => Parcels.courier.is (Some (pick courierIds 7))
  | 7 => Parcels.courier.is None
  | 8 => Parcels.courier.isNull
  | 9 => Parcels.courier.notNull
  | 10 => Parcels.courier.atLeast (Some (pick courierIds 7))
  | 11 => Parcels.courier.atMost None
  | 12 => Parcels.delivered.is (Random.drawChance 2)
  | 13 => Parcels.owner.is (pick texts "")
  | _ => Parcels.tracking.is (pick (depot.parcels.map .tracking) "T1ada")

def parcelCondition (depot: Depot): (depth: Nat) → {State Nat} Sql.Condition Parcel
  | Zero => parcelLeaf depot
  | Succ depth =>
    match Random.drawBelow 6 with
      | 0 => (parcelCondition depot depth).not
      | 1 => (parcelCondition depot depth).and (parcelCondition depot depth)
      | 2 => (parcelCondition depot depth).or (parcelCondition depot depth)
      | 3 => (parcelCondition depot depth).notTrue
      | _ => parcelLeaf depot

def courierCondition (): {State Nat} Sql.Condition Courier := match Random.drawBelow 5 with
  | 0 => Couriers.id.is (pick courierIds 7)
  | 1 => Couriers.id.atLeast (pick courierIds 7)
  | 2 => Couriers.name.is (pick texts "")
  | 3 => (Couriers.name.is (pick texts "")).not
  | _ => Couriers.id.atMost largest

def eventCondition (): {State Nat} Sql.Condition Event := match Random.drawBelow 4 with
  | 0 => Events.kind.is (pick ["delivered", "sorted", "it's \"here\""] "")
  | 1 => Events.parcel.atMost (pick someIds 1)
  | 2 => Events.id.atLeast (pick someIds 1)
  | _ => (Events.kind.is "delivered").not

def parcelOrder (): {State Nat} Sql.Order Parcel := match Random.drawBelow 8 with
  | 0 => Parcels.grams.ascending
  | 1 => Parcels.grams.descending
  | 2 => Parcels.courier.ascending
  | 3 => Parcels.courier.descending
  | 4 => Parcels.delivered.ascending
  | 5 => Parcels.delivered.descending
  | 6 => Parcels.id.ascending
  | _ => Parcels.id.descending

--| The order, perhaps with more orders after it, perhaps limited: ties
--| are left open as often as not.
def finished (sorted: Sql.Sorted Depot Parcel out): {State Nat} Sql.Sorted Depot Parcel out :=
  let second := if Random.drawChance 2 then sorted.thenBy (parcelOrder ()) else sorted
  let keyed := if Random.drawChance 2 then second.thenBy Parcels.id.ascending else second
  if Random.drawChance 2 then keyed.limit (Random.drawBelow 6) else keyed

def genQuery (depot: Depot) (number: Nat): {State Nat} Case :=
  let narrowed := parcels.where (parcelCondition depot 2)
  let name := (kind: Text) => "generated ${number}, ${kind}"
  match Random.drawBelow 20 with
    | 0 => ofQuery (name "where") depot narrowed
    | 1 => ofQuery (name "where twice") depot (narrowed.where (parcelCondition depot 1))
    | 2 => ofSorted (name "sorted") depot (finished (narrowed.sortBy (parcelOrder ())))
    | 3 => ofSorted (name "sorted, every row") depot (finished (parcels.sortBy (parcelOrder ())))
    | 4 =>
      let ordered := if Random.drawChance 2 then narrowed.orderBy Parcels.grams else narrowed.orderBy Parcels.courier
      let keyed := if Random.drawChance 2 then ordered.thenBy Parcels.id else ordered
      ofOrdered (name "ordered") depot (if Random.drawChance 2 then keyed.limit (Random.drawBelow 5) else keyed)
    | 5 => ofFrom (name "join") depot (narrowed.join (couriers.where (courierCondition ())) Depot.carriedBy.toTarget)
    | 6 =>
      ofFrom
        (name "left join")
        depot
        (narrowed.leftJoin (couriers.where (courierCondition ())) Depot.carriedBy.toTarget)
    | 7 =>
      let joined := narrowed.leftJoin couriers Depot.carriedBy.toTarget
      let sorted :=
        if Random.drawChance 2 then joined.sortBy Couriers.id.ifAny.descending
        else joined.sortBy Couriers.id.ifAny.ascending
      let keyed := if Random.drawChance 2 then sorted.thenBy Parcels.id.ofLeft.ascending else sorted
      ofSorted
        (name "left join, by the null side")
        depot
        (if Random.drawChance 2 then keyed.limit (Random.drawBelow 6) else keyed)
    | 8 =>
      let joined := couriers.leftJoin narrowed Depot.carriedBy.fromTarget
      if Random.drawChance 2 then
        ofSorted
          (name "loads, counted")
          depot
          (joined.groupBy Couriers.id.ofLeft Parcels.id.ifAny.counted |> .sortBy Sql.byKey.ascending)
      else
        ofGroups
          (name "loads, count(*), bounded")
          depot
          (joined.groupBy Couriers.id.ofLeft Sql.count |> .having (Sql.atMost (Random.drawBelow 3).toInt))
    | 9 =>
      ofQuery
        (name "exists events")
        depot
        (narrowed.whereAny (events.where (eventCondition ())) Depot.eventOf.fromTarget)
    | 10 =>
      ofQuery
        (name "not exists events")
        depot
        (narrowed.whereNone (events.where (eventCondition ())) Depot.eventOf.fromTarget)
    | 11 =>
      ofQuery
        (name "not exists courier")
        depot
        (narrowed.whereNone (couriers.where (courierCondition ())) Depot.carriedBy.toTarget)
    | 12 =>
      ofSorted
        (name "events of some parcels")
        depot
        (events.where (eventCondition ()) |> .whereAny narrowed Depot.eventOf.toTarget |> .sortBy Events.id.descending)
    | 13 =>
      (match Random.drawBelow 6 with
        | 0 => ofRows (name "count") depot (narrowed.total Sql.count)
        | 1 => ofRows (name "sum") depot (narrowed.total Parcels.grams.expr.sum)
        | 2 => ofRows (name "sum or zero") depot (narrowed.total Parcels.grams.expr.sumOrZero)
        | 3 => ofRows (name "least") depot (narrowed.total Parcels.grams.expr.least)
        | 4 => ofRows (name "greatest of a column with nulls") depot (narrowed.total Parcels.courier.expr.greatest)
        | _ => ofRows (name "counted, a column with nulls") depot (narrowed.total Parcels.courier.expr.counted))
    | 14 =>
      (match Random.drawBelow 3 with
        | 0 => ofGroups (name "by owner, count") depot (narrowed.groupBy Parcels.owner.expr Sql.count)
        | 1 =>
          ofGroups
            (name "by owner, sum, bounded")
            depot
            (narrowed.groupBy Parcels.owner.expr Parcels.grams.expr.sum |> .having (Sql.atLeast (pick weights 0).toInt))
        | _ =>
          ofGroups (name "by tracking, least") depot (narrowed.groupBy Parcels.tracking.expr Parcels.grams.expr.least))
    | 15 =>
      (match Random.drawBelow 3 with
        | 0 =>
          ofSorted
            (name "by courier, count, nulls first")
            depot
            (narrowed.groupBy Parcels.courier.expr Sql.count |> .sortBy Sql.byKey.descending)
        | 1 =>
          ofSorted
            (name "by delivered, least")
            depot
            (narrowed.groupBy Parcels.delivered.expr Parcels.grams.expr.least |> .sortBy Sql.byKey.ascending)
        | _ =>
          ofSorted
            (name "by courier, by total, limited")
            depot
            (narrowed.groupBy Parcels.courier.expr Sql.count
              |> .sortBy Sql.byTotal.descending
              |> .thenBy Sql.byKey.ascending
              |> .limit (Random.drawBelow 4)))
    | 16 => ofRows (name "any") depot narrowed.any
    | 17 =>
      ofRows
        (name "two values of each")
        depot
        (narrowed.select
          (Sql.choose ((owner: Text) (courier: Option Nat) => (owner, courier))
            |> .of Parcels.owner.expr
            |> .of Parcels.courier.expr))
    | 18 =>
      ofSorted
        (name "joined to itself on weight")
        depot
        (narrowed.join parcels { left = Parcels.grams.field, right = Parcels.grams.field }
          |> .sortBy Parcels.id.ofLeft.ascending
          |> .thenBy Parcels.id.ofRight.descending)
    | _ =>
      ofSorted
        (name "one value, sorted by others")
        depot
        (finished
          (narrowed.sortBy (parcelOrder ()) |> .select (Sql.choose ((grams: Nat) => grams) |> .of Parcels.grams.expr)))

def genParcel (depot: Depot): {State Nat} Parcel :=
  newParcel
    (pick [1, 2, 3, 8, 9, largest] 1)
    (pick (depot.parcels.map .tracking ++ ["new", "new'er"]) "new")
    (pick texts "")
    (pick weights 0)
    (pick [None, Some 7, Some 8, Some 99] None)
    (Random.drawChance 2)

def genChange (depot: Depot): {State Nat} Sql.Change Parcel := match Random.drawBelow 6 with
  | 0 => Parcels.delivered.to (Random.drawChance 2)
  | 1 => Parcels.grams.to (pick weights 0)
  | 2 => Parcels.courier.to (pick [None, Some 7, Some 8, Some 99] None)
  | 3 => Parcels.tracking.to (pick (depot.parcels.map .tracking ++ ["new"]) "new")
  | 4 => Parcels.id.to (pick [1, 2, 9, largest] 9)
  | _ => Parcels.owner.to (pick texts "")

def genSimpleWrite (depot: Depot): {State Nat} (Text, Sql.Write Depot) := match Random.drawBelow 10 with
  | 0 => ("insert a parcel", Parcels.table.insert (genParcel depot))
  | 1 => ("insert a parcel", Parcels.table.insert (genParcel depot))
  | 2 => ("insert a courier", Couriers.table.insert (newCourier (pick [7, 8, 9, 10] 9) (pick texts "")))
  | 3 => ("insert an event", Events.table.insert (newEvent (pick [1, 2, 50] 50) (pick [1, 2, 3, 99] 1) (pick texts "")))
  | 4 => ("set one column", Parcels.table.set [genChange depot] (parcelCondition depot 1))
  | 5 =>
    -- One column set twice is a known difference (among `fixedWrites`), so the two are different columns.
    let first := genChange depot
    let second := genChange depot
    (
      "set two columns",
      Parcels.table.set (if first.name == second.name then [first] else [first, second]) (parcelCondition depot 1)
    )
  | 6 =>
    -- A row that isn't there, changed to a tracking that is taken, is a known difference (among `fixedWrites`), so
    -- one that isn't there gets a tracking of its own.
    let new := genParcel depot
    let there := depot.parcels.any (.id == new.id)
    ("change a parcel", Parcels.table.change (if there then new else { new | tracking = "its own" }))
  | 7 => ("delete parcels", Parcels.table.delete (parcelCondition depot 1))
  | 8 => ("delete couriers", Couriers.table.delete (courierCondition ()))
  | _ => ("delete events", Events.table.delete (eventCondition ()))

def genWrite (depot: Depot) (number: Nat): {State Nat} (Text, Sql.Write Depot) :=
  let (first, write) := genSimpleWrite depot
  if Random.drawChance 4 then
    let (second, next) := genSimpleWrite depot
    ("generated write ${number}, ${first}, then ${second}", write.then next)
  else ("generated write ${number}, ${first}", write)

-- Edges: statements whose values a database can't hold, and writes that
-- clash each way.

def edges (state: Depot): List Case := [
  ofQuery "known: a zero byte in a condition's text" state (ownedBy "zero\u{0}byte"),
  ofQuery "known: a number past bigint in a condition" state (parcels.where (Parcels.grams.atLeast (largest + 1))),
  ofGroups "known: a bound past bigint on a sum" state
    (parcels.groupBy Parcels.owner.expr Parcels.grams.expr.sum |> .having (Sql.atLeast (largest.toInt + 1))),
  ofSorted "known: a limit past bigint" state (parcels.sortBy Parcels.id.ascending |> .limit (largest + 1)),
  ofQuery "edge: text with a quote and a backslash" state (ownedBy "o'brien\\"),
  ofQuery "edge: equal to null is never true" state (parcels.where (Parcels.courier.is None)),
  ofQuery "edge: nor is its opposite" state (parcels.where (Parcels.courier.is None).not),
  ofQuery "edge: but 'is not true' is" state (parcels.where (Parcels.courier.is None).notTrue)
]

def fixedWrites: List (Text, Sql.Write Depot) := [
  ("a new parcel", Parcels.table.insert (newParcel 6 "SW6" "cy" 5 None False)),
  ("a parcel whose key is taken", Parcels.table.insert (newParcel 1 "SW9" "cy" 5 None False)),
  ("a parcel whose tracking is taken", Parcels.table.insert (newParcel 6 "SW1" "cy" 5 None False)),
  ("a parcel whose courier isn't there", Parcels.table.insert (newParcel 6 "SW6" "cy" 5 (Some 99) False)),
  ("a parcel with a zero byte", Parcels.table.insert (newParcel 6 "SW\u{0}6" "cy" 5 None False)),
  ("a parcel heavier than bigint", Parcels.table.insert (newParcel 6 "SW6" "cy" (largest + 1) None False)),
  ("a parcel at bigint's top", Parcels.table.insert (newParcel largest "SW6" "cy" largest None False)),
  (
    "delivered, with its event",
    Parcels.table.set [Parcels.delivered.to True] (Parcels.id.is 4)
      |> .then (Events.table.insert (newEvent 5 4 "delivered"))
  ),
  (
    "delivered, but the parcel isn't there",
    Parcels.table.set [Parcels.delivered.to True] (Parcels.id.is 9)
      |> .then (Events.table.insert (newEvent 5 9 "delivered"))
  ),
  (
    "an insert, then one that clashes: neither",
    Couriers.table.insert (newCourier 10 "Tortoise") |> .then (Couriers.table.insert (newCourier 7 "Swift"))
  ),
  ("a courier with parcels deleted", Couriers.table.delete (Couriers.id.is 7)),
  ("a courier with none deleted", Couriers.table.delete (Couriers.id.is 9)),
  ("a parcel with events deleted", Parcels.table.delete (Parcels.id.is 3)),
  ("a parcel without deleted", Parcels.table.delete (Parcels.id.is 4)),
  ("every event deleted", Events.table.delete (Events.id.atLeast 0)),
  ("a tracking set to one that is taken", Parcels.table.set [Parcels.tracking.to "SW1"] (Parcels.id.is 2)),
  ("a tracking set to its own", Parcels.table.set [Parcels.tracking.to "SW1"] (Parcels.id.is 1)),
  ("one tracking set on two rows", Parcels.table.set [Parcels.tracking.to "SW9"] (Parcels.owner.is "ada")),
  ("one tracking set on no rows", Parcels.table.set [Parcels.tracking.to "SW1"] (Parcels.owner.is "zed")),
  ("a key moved from under its events", Parcels.table.set [Parcels.id.to 30] (Parcels.id.is 3)),
  ("a key moved, with no events", Parcels.table.set [Parcels.id.to 40] (Parcels.id.is 4)),
  ("a key moved onto another", Parcels.table.set [Parcels.id.to 1] (Parcels.id.is 4)),
  ("a courier set to one that isn't there", Parcels.table.set [Parcels.courier.to (Some 99)] (Parcels.id.is 1)),
  ("a weight set past bigint", Parcels.table.set [Parcels.grams.to (largest + 1)] (Parcels.id.is 1)),
  ("a parcel changed", Parcels.table.change (newParcel 2 "SW2" "o'brien" 0 (Some 9) False)),
  ("a parcel changed to a tracking that is taken", Parcels.table.change (newParcel 2 "SW1" "ada" 20 None True)),
  ("a parcel that isn't there changed", Parcels.table.change (newParcel 60 "SW60" "ada" 20 None True)),
  ("known: one column set twice", Parcels.table.set [Parcels.grams.to 1, Parcels.grams.to 2] (Parcels.id.is 1)),
  (
    "known: a parcel that isn't there changed to a tracking that is taken",
    Parcels.table.change (newParcel 60 "SW1" "ada" 20 None True)
  )
]

--| Two weights that sum past bigint.
def heavy: Depot := {
  parcels = [newParcel 1 "H1" "ada" largest None False, newParcel 2 "H2" "ada" largest None True],
  couriers = [],
  events = []
}

def heavyCases: List Case := [
  ofSorted "bigint's top, read back and sorted" heavy
    (parcels.sortBy Parcels.grams.descending |> .thenBy Parcels.id.ascending),
  ofRows "the greatest at bigint's top" heavy (parcels.total Parcels.grams.expr.greatest),
  ofRows "known: a sum past bigint" heavy (parcels.total Parcels.grams.expr.sum),
  ofGroups "known: a group's sum past bigint" heavy (parcels.groupBy Parcels.owner.expr Parcels.grams.expr.sum)
]

-- Running

--| The cases whose difference is known, by the start of their names:
--| printed and counted apart, and not a failure. One that agrees after all
--| is a failure, so the list is kept true.
def known: List Text := ["known: "]

def isKnown (name: Text): Bool := known.any (start => name.startsWith start)

type Run = {
  connection: Postgres.Connection,
  compared: Nat,
  differences: Nat,
  knownSeen: Nat
}

def send (statement: Sql.Statement): Postgres.Query := { text = statement.text, values = statement.values.map .sent }

def sentAs (statement: Sql.Statement): Text := "    ${statement.text}\n    values ${statement.values.map .sent}"

--| Counts a comparison, and prints it if it is a difference.
def Run.settle (run: Run) (name: Text) (sent: List Sql.Statement) (difference: Option (Text, Text)): {IO} Run :=
  let expected := isKnown name
  let counted := { run | compared = run.compared + 1 }
  match difference with
    | None =>
      if expected then
        IO.print "NO LONGER DIFFERENT (take it off the known list): ${name}"
        { counted | differences = run.differences + 1 }
      else counted
    | Some (model, server) =>
      IO.print "${if expected then "known difference" else "DIFFERENCE"}: ${name}"
      sent.forEach (IO.print ∘ sentAs)
      IO.print "    model:  ${model}"
      IO.print "    server: ${server}"
      if expected then { counted | knownSeen = run.knownSeen + 1 } else { counted | differences = run.differences + 1 }

def Run.read (run: Run) (one: Case): {Net, Clock, IO} Run :=
  let (answer, after) := run.connection.ask (send one.statement)
  let difference := match answer with
    | Ok found => one.judge found
    | Err failure => Some (one.expected, failure.describe)
  { run | connection = after }.settle one.name [one.statement] difference

def Run.readAll (run: Run) (list: List Case): {Net, Clock, IO} Run := list.foldLeft run (soFar one => soFar.read one)

--| A write's steps, in order, inside a transaction: a step refused by
--| the rows it returns throws its clash, which takes the earlier steps
--| back, as `Sql.Write` requires of whoever runs it.
def performSteps: List Sql.Step → {Postgres.Asking, Throw Sql.Clash} ()
  | [] => ()
  | [step, ..rest] =>
    let answer := Postgres.Asking.ask (send step.statement)
    let refused := match step.noRow, step.atRows with
      | Some clash, _ if answer.rows.isEmpty => Some clash
      | _, Some (count, clash) if count ≤ answer.rows.length => Some clash
      | _, _ => None
    match refused with
      | Some clash => Throw.throw clash
      | None => performSteps rest

--| Empties the three tables and stores `state` with the library's own
--| inserts.
def Run.fill (run: Run) (state: Depot): {Net, Clock, IO} Run :=
  let inserts :=
    state.couriers.flatMap (row => (Couriers.table.insert row).steps)
      ++ state.parcels.flatMap (row => (Parcels.table.insert row).steps)
      ++ state.events.flatMap (row => (Events.table.insert row).steps)
  let (answer, after) := run.connection.run [
    Postgres.Query.plain "truncate events, parcels, couriers",
    ..inserts.map (step => send step.statement)
  ]
  let stored := match answer with
    | Ok answers => (answers.drop 1).all (one => !one.rows.isEmpty) ∧ answers.length == inserts.length + 1
    | Err _ => False
  if stored then { run | connection = after }
  else
    IO.print "DIFFERENCE: the model could not be stored: ${state}"
    { run | connection = after, differences = run.differences + 1 }

--| The three tables, each compared with the model's.
def Run.holds (run: Run) (name: Text) (state: Depot): {Net, Clock, IO} Run := run.readAll [
  ofQuery "couriers after ${name}" state couriers,
  ofQuery "parcels after ${name}" state parcels,
  ofQuery "events after ${name}" state events
]

--| Whether an error's code is the kind of refusal the model gave.
def fits (clash: Sql.Clash) (code: Text): Bool := match clash with
  | Taken _ => code == "23505"
  | Missing _ _ _ => code == "23503"
  | StillUsed _ _ _ => code == "23503"
  | CantHold _ _ => code.startsWith "22"

--| Sends a write as one transaction and compares how it ended, and the
--| tables afterwards, with the model; then puts the tables back.
def Run.write (run: Run) (state: Depot) (name: Text) (write: Sql.Write Depot): {Net, Clock, IO} Run :=
  let (ended, after) := run.connection.transaction (tries := 3) (() => performSteps write.steps)
  let model := write.apply state
  let modelSays := match model with
    | Ok _ => "saved"
    | Err clash => "refused: ${clash}"
  let (agrees, serverSays) := match ended, model with
    | Saved _, Ok _ => (True, "saved")
    | Saved _, Err (CantHold _ _) => (write.steps.isEmpty, "saved")
    | Saved _, Err _ => (False, "saved")
    | Declined clash, Err expected => (clash == expected, "refused: ${clash}")
    | Declined clash, Ok _ => (False, "refused: ${clash}")
    | NotSaved (StatementRefused error), Err expected => (fits expected error.code, error.describe)
    | NotSaved why, _ => (False, why.describe)
    | NobodyKnows why, _ => (False, "nobody knows: ${why.describe}")
  let sent := write.steps.map .statement
  let outcome :=
    { run | connection = after }.settle
      "${name}: how it ended"
      sent
      (if agrees then None else Some (modelSays, serverSays))
  -- After a write known to differ the tables are whatever the difference left: put back, not compared.
  if isKnown name then outcome.fill state
  else
    let checked := outcome.holds name (write.leaves state)
    match ended with
      | Saved _ => checked.fill state
      | _ => checked

def Run.writeAll (run: Run) (state: Depot) (writes: List (Text, Sql.Write Depot)): {Net, Clock, IO} Run :=
  writes.foldLeft run (soFar (name, write) => soFar.write state name write)

def Run.plainly (run: Run) (texts: List Text): {Net, Clock, IO} Run :=
  let (answer, after) := run.connection.run (texts.map Postgres.Query.plain)
  match answer with
    | Ok _ => { run | connection = after }
    | Err failure =>
      IO.print "DIFFERENCE: the tables could not be made: ${failure.describe}"
      { run | connection = after, differences = run.differences + 1 }

--| One generated model with `count` queries and a third as many writes.
def Run.round (run: Run) (seed count: Nat): {Net, Clock, IO} Run :=
  let (depot, queries, writes) := Random.eval seed (() =>
    let made := genDepot ()
    (made, (0 ..< count).map (number => genQuery made number), (0 ..< count / 3).map (number => genWrite made number)))
  let before := run.differences
  let done :=
    run.fill depot
      |> .holds "storing the model" depot
      |> .readAll queries
      |> .readAll (edges depot)
      |> .writeAll depot writes
  if done.differences == before then done
  else
    IO.print "  the model of seed ${seed}: ${depot}"
    done

def compare (connection: Postgres.Connection) (seed count: Nat): {Net, Clock, IO} Run :=
  let start: Run := { connection, compared = 0, differences = 0, knownSeen = 0 }
  let fixed :=
    start.plainly pairsTables
      |> .readAll fixedPairs
      |> .plainly tables
      |> .fill big
      |> .holds "storing the fixed model" big
      |> .readAll (fixedOn big)
      |> .readAll (edges big)
      |> .writeAll big fixedWrites
      |> .fill heavy
      |> .readAll heavyCases
  (0 ..< 3).foldLeft fixed (soFar round => soFar.round (seed + round) count)

def main (): {IO} ExitStatus := Net.real (() =>
  Clock.real (() =>
    match IO.args () with
      | [portText, database, seedText, countText] =>
        let seed := seedText.toNat.getOr 1
        let settings: Postgres.Settings :=
          { address = { host = "127.0.0.1", port = portText.toNat.getOr 5432 }, user = "desk", database }
        (match Postgres.connect settings with
          | Err failure =>
            IO.print "can't connect: ${failure.describe}"
            ExitStatus.failure
          | Ok connection =>
            let run := compare connection seed (countText.toNat.getOr 40)
            let _ := run.connection.close
            IO.print
              "${database}, seed ${seed}: ${run.compared} comparisons, ${run.differences} differences, ${run.knownSeen} known differences"
            if run.differences == 0 ∧ run.connection.isOpen then ExitStatus.success else ExitStatus.failure)
      | _ =>
        IO.print "usage: stitchwort run agreement.sw -- PORT DATABASE SEED COUNT"
        ExitStatus.of 2))
