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
-- exit status is 1. A difference already reported can be named in `known`:
-- it is then printed and counted apart, and doesn't fail the run.
--
-- The last thing printed is what became of the generated operations, a line
-- for each kind: how many were made, how many reached PostgreSQL, how many
-- writes were saved, how many `told` something (a query whose answer isn't
-- what empty tables give, a write that changed a row), and why the others
-- were refused. The run fails when a kind never got there, since it then
-- compared nothing (SW-8540): from 24 to 26 December 2026 every generated add
-- was refused before it was sent, and no difference was found among them.
-- agreement.txt is what it printed against PostgreSQL 18.6 at the defaults.
import Std (
  Bool,
  Char,
  Clock,
  Date,
  DecEq,
  Duration,
  Entropy,
  ExitStatus,
  IO,
  Instant,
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

@[sql]
type Parcel = {
  id: Nat,
  tracking: Text,
  owner: Text,
  grams: Nat,
  courier: Option Nat,
  delivered: Bool
}

@[sql]
type Courier = { id: Nat, name: Text }

@[sql]
type Event = { id: Nat, parcel: Nat, kind: Text }

type Depot = {
  parcels: List Parcel,
  couriers: List Courier,
  events: List Event
}

instance Depot.blank: Blank Depot := { blank = { parcels = [], couriers = [], events = [] } }

def Depot.carriedBy: Sql.Link Depot Parcel Courier := Sql.link .parcels .courier (to := .couriers) (key := .id)

def Depot.eventOf: Sql.Link Depot Event Parcel := Sql.link .events .parcel (to := .parcels) (key := .id)

def Couriers.table: Sql.Table Depot Courier := Sql.table .couriers (key := .id) |> .referredToBy Depot.carriedBy

def Parcels.table: Sql.Table Depot Parcel :=
  Sql.table .parcels (key := .id) |> .withUnique .tracking |> .refersBy Depot.carriedBy |> .referredToBy Depot.eventOf

def Events.table: Sql.Table Depot Event := Sql.table .events (key := .id) |> .refersBy Depot.eventOf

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
  judge: Postgres.Answer → Option (Text, Text),
  tells: Bool, -- whether the model's answer is another than of empty tables
  kind: Option Text := None, -- of a generated case, for the count of what became of them
  orError: Option Text := None -- an error's code the server may answer instead, where the library says it may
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
    (read: List Sql.Cell → Result a Sql.Unread) (expected ofNothing: List a):
    Case :=
  {
    name,
    statement,
    tells = !(sameBag expected ofNothing),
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
    tells = 0 < length,
    expected = "the first ${length} of these runs, each in any order: ${runs}",
    judge = answer =>
      match readRows read answer with
        | Err why => Some ("${runs}", "not read: ${why}")
        | Ok found =>
          if found.length == length ∧ runsAllow runs found then None
          else Some ("the first ${length} of these runs, each in any order: ${runs}", "${found}")
  }

--| Tables with no rows. What a query answers of them says nothing, and is
--| what many a wrong statement answers too.
interface Blank (db: Type) = { blank: db }

--| A clash by its kind alone, for counting.
def reason (clash: Sql.Clash): Text := match clash with
  | Taken _ => "taken"
  | Missing _ _ _ => "missing"
  | StillUsed _ _ _ => "still used"
  | CantHold _ _ _ => "can't hold"
  | Sql.Clash.IsMade _ _ => "is made"
  | Sql.Clash.NotMade _ => "not made"
  | Sql.Clash.NoSuchRow _ => "no such row"
  | Sql.Clash.CheckFails _ _ => "check fails"

--| What became of the generated operations of one kind.
type Fate = {
  kind: Text,
  writes: Bool, -- a write or an add, not a query
  made: Nat := 0,
  sent: Nat := 0, -- reached PostgreSQL: its own statements, or what the library asks before them
  saved: Nat := 0,
  told: Nat := 0, -- a query with an answer that empty tables don't give, a write that was saved and changed a row
  refusals: List (Text, Nat) := []
}

def countUp (counts: List (Text, Nat)) (name: Text): List (Text, Nat) :=
  if counts.any (.fst == name) then counts.map ((other, count) => (other, if other == name then count + 1 else count))
  else counts ++ [(name, 1)]

--| Why this kind has tested nothing, or not what it is for.
def Fate.starved (fate: Fate): Option Text :=
  if fate.made == 0 then Some "never made"
  else if fate.sent == 0 then Some "never reached PostgreSQL"
  else if fate.writes ∧ fate.saved == 0 then Some "never saved"
  else if fate.told == 0 then Some (if fate.writes then "never changed a row" else "never gave a row")
  else None

def Fate.line (fate: Fate): Text :=
  let cell := (number: Nat) => number.toText.padLeft 7 ' '
  let refusals :=
    if fate.refusals.isEmpty then "" else "  ${(fate.refusals.map ((why, count) => "${why} ${count}")).joinWith ", "}"
  let note := match fate.starved with
    | Some why => "  <-- ${why}"
    | None => ""
  "${fate.kind.padRight 58 ' '}${cell fate.made}${cell fate.sent}${if fate.writes then cell fate.saved else "      -"}${cell fate.told}${refusals}${note}"

def heading: Text := "${"kind".padRight 58 ' '}   made   sent  saved   told  refused"

-- The library's kinds of select, each as a case. Every use of the names
-- `Sql.Ordered`, `Sql.Ordered`, `Sql.Rows`, `Sql.From` and `Sql.Groups` by
-- the comparing is here.

def ofQuery [auto eq: DecEq a] [auto show: Show a] [auto empty: Blank db] (name: Text)
    (state: db) (query: Sql.Query db a):
    Case :=
  Case.bag name query.statement query.read (query.run state) (query.run Blank.blank)

def ofRows [auto eq: DecEq a] [auto show: Show a] [auto empty: Blank db] (name: Text) (state: db) (rows: Sql.Rows db a):
    Case :=
  Case.bag name rows.statement rows.read (rows.run state) (rows.run Blank.blank)

def ofOne [auto eq: DecEq a] [auto show: Show a] [auto empty: Blank db] (name: Text) (state: db) (one: Sql.One db a):
    Case :=
  ofRows name state one.listed

def ofFrom [auto eq: DecEq a] [auto show: Show a] [auto empty: Blank db] (name: Text) (state: db) (from: Sql.From db a):
    Case :=
  ofRows name state from.listed

def ofGroups [auto eq: DecEq (Sql.Group k t)] [auto show: Show (Sql.Group k t)] [auto empty: Blank db] (name: Text)
    (state: db) (groups: Sql.Groups db k t):
    Case :=
  ofRows name state groups.listed

def ofOrdered [auto eq: DecEq out] [auto show: Show out] (name: Text) (state: db) (sorted: Sql.Ordered db row out):
    Case :=
  Case.inOrder name sorted.statement sorted.read
    (sorted.whole state)
    (first second => sorted.inOrder first second ∧ sorted.inOrder second first)
    sorted.shown
    sorted.count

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
def ownedBy (owner: Text): Sql.Query Depot Parcel := parcels.whereIs (.owner) owner

def label (id: Nat): Sql.Rows Depot (Text, Text) :=
  parcels.whereIs (.id) id
    |> .join couriers Depot.carriedBy.toTarget
    |> .select
      (Sql.Choice.of ((tracking courier: Text) => (tracking, courier))
        |> .with (Sql.ofLeft (.tracking))
        |> .with (Sql.ofRight (.name)))

def loads (total: Sql.Total (Sql.Joined Courier (Option Parcel)) Nat): Sql.Groups Depot Nat Nat :=
  couriers.leftJoin parcels Depot.carriedBy.fromTarget |> .groupBy (Sql.ofLeft (.id)) total

def carried (grams: Nat) (name: Text):
    Sql.Ordered Depot (Sql.Joined Parcel (Option Courier)) (Sql.Joined Parcel (Option Courier)) :=
  parcels.where (.grams) (Sql.atLeast grams)
    |> .leftJoin (couriers.whereIs (.name) name) Depot.carriedBy.toTarget
    |> .ordered (Sql.ofLeft (.id)).ascending

def fixedOn (state: Depot): List Case := [
  ofRows "a parcel with its courier's name" state (label 1),
  ofRows "and no row while it has none" state (label 2),
  ofOrdered "every parcel with its courier if any" state
    (parcels.leftJoin couriers Depot.carriedBy.toTarget |> .ordered (Sql.ofLeft (.id)).ascending),
  ofQuery "parcels with no event" state (parcels.whereNone events Depot.eventOf.fromTarget),
  ofOrdered "an owner's events, newest first" state
    (events.whereAny (ownedBy "bob") Depot.eventOf.toTarget |> .ordered (Sql.descending (.id))),
  ofOrdered "each courier's load, counted" state (loads (Sql.ifAny (.id)).counted |> .ordered Sql.byKey.ascending),
  ofOrdered "each courier's load, count(*)" state (loads Sql.count |> .ordered Sql.byKey.ascending),
  ofGroups "owners over a weight" state
    (parcels.groupBy (Sql.the (.owner)) (Sql.the (.grams)).sum |> .having .total (Sql.atLeast 1000)),
  ofQuery "one parcel of each kind, all level" state (parcels.firstOfEach (Sql.the .delivered) []),
  ofQuery "the heaviest of each kind, two level" state
    (parcels.firstOfEach (Sql.the .delivered) [Sql.descending .grams]),
  ofQuery "the first by courier, nulls last" state (parcels.firstOfEach (Sql.the .owner) [Sql.ascending .courier]),
  ofQuery "the first by courier, nulls first" state (parcels.firstOfEach (Sql.the .owner) [Sql.descending .courier]),
  ofQuery "one parcel of each courier, none being one" state (parcels.firstOfEach (Sql.the .courier) []),
  ofOrdered "the three heaviest" state
    (parcels.ordered (Sql.descending (.grams)) |> .thenBy (Sql.ascending (.id)) |> .limit 3),
  ofOrdered "the three heaviest, ties left open" state (parcels.ordered (Sql.descending (.grams)) |> .limit 1),
  ofOne "an owner still waits" state (ownedBy "ada" |> .whereIs (.delivered) False |> .any),
  ofOne "an owner doesn't" state (ownedBy "bob" |> .whereIs (.delivered) False |> .any),
  ofOne "a sum of no rows" state (ownedBy "zed" |> .total (Sql.the (.grams)).sum),
  ofOne "a sum" state (ownedBy "bob" |> .total (Sql.the (.grams)).sum),
  ofOne "a sum or zero of no rows" state (ownedBy "zed" |> .total (Sql.the (.grams)).sumOrZero),
  ofOne "a count of no rows" state (ownedBy "zed" |> .total Sql.count),
  ofOne "the least of no rows" state (ownedBy "zed" |> .total (Sql.the (.grams)).least),
  ofOne "the least" state (ownedBy "ada" |> .total (Sql.the (.grams)).least),
  ofOne "the greatest" state (ownedBy "ada" |> .total (Sql.the (.grams)).greatest),
  ofOrdered "groups by a column with nulls, nulls first" state
    (parcels.groupBy (Sql.the (.courier)) Sql.count |> .ordered Sql.byKey.descending),
  ofOrdered "by a column with nulls, descending" state
    (parcels.ordered (Sql.descending (.courier))
      |> .thenBy (Sql.descending (.id))
      |> .select (Sql.Choice.of ((id: Nat) => id) |> .with (Sql.the (.id)))),
  ofOrdered "a left join to a narrowed table" state (carried 10 "Swift"),
  ofOrdered "and with every parcel" state (carried 1 "Swift"),
  ofOrdered "groups with a bound, by total" state
    (loads (Sql.ifAny (.id)).counted
      |> .having .total (Sql.atMost 1)
      |> .ordered Sql.byTotal.descending
      |> .thenBy Sql.byKey.ascending),
  ofQuery "parcels with no courier there" state (parcels.whereNone couriers Depot.carriedBy.toTarget),
  ofOrdered "a table joined to itself" state
    (parcels.join parcels { left = Sql.field (.grams), right = Sql.field (.grams) }
      |> .ordered (Sql.ofLeft (.id)).ascending
      |> .thenBy (Sql.ofRight (.id)).descending),
  ofQuery "exists over the same table" state
    (events.whereAny (events.whereIs (.kind) "delivered") { left = Sql.field (.id), right = Sql.field (.parcel) }),
  ofOrdered "a value of the null side, descending, limited" state
    (parcels.leftJoin couriers Depot.carriedBy.toTarget
      |> .ordered (Sql.ifAny (.id)).descending
      |> .thenBy (Sql.ofLeft (.id)).ascending
      |> .limit 4
      |> .select (Sql.Choice.of ((courier: Option Nat) => courier) |> .with (Sql.ifAny (.id)))),
  ofOrdered "an owner's parcels over a weight, lightest first" state
    (ownedBy "ada"
      |> .where (.grams) (Sql.atLeast 10)
      |> .orderBy (.grams)
      |> .thenBy (Sql.ascending (.id))
      |> .limit 1)
]

instance rowsBlank: Blank (List a) := { blank = [] }

def pairs: List Sql.Example.Pair :=
  [{ a = 1, b = None }, { a = 2, b = Some 1 }, { a = 3, b = Some 1 }, { a = 4, b = Some 9 }, { a = 5, b = None }]

-- `pairs` is not a state its own table allows (`b` is unique there): the
-- hand comparison's rows, kept, in a table of the database without the
-- constraint.
def pairsTables: List Text := ["drop table if exists pairs, sub, wide",
  "create table wide (id bigint primary key, \"parcelsCarriedByTheCouriersOfThisDepotInTheYearCountedAllOf\" bigint not null)",
  "insert into wide values (1, 7), (2, 5), (3, 7)", "create table pairs (a bigint primary key, b bigint)",
  "create table sub (a bigint primary key, b bigint)",
  "insert into pairs values (1, null), (2, 1), (3, 1), (4, 9), (5, null)", "insert into sub select * from pairs"]

def fixedPairs: List Case :=
  let all := Sql.Example.table.all
  let sub := { Sql.Example.table | name = "sub" }.all
  let up: Sql.On Sql.Example.Pair Sql.Example.Pair :=
    { left = Sql.field Sql.Example.b, right = Sql.field Sql.Example.a }
  let down: Sql.On Sql.Example.Pair Sql.Example.Pair :=
    { left = Sql.field Sql.Example.a, right = Sql.field Sql.Example.b }
  [
    ofOrdered "pairs: joined to itself" pairs (all.join all up |> .ordered (Sql.ofLeft Sql.Example.a).ascending),
    ofOrdered "pairs: left-joined to itself, narrowed" pairs
      (all.leftJoin (all.where Sql.Example.a (Sql.atMost 1)) up |> .ordered (Sql.ofLeft Sql.Example.a).descending),
    ofOrdered "pairs: exists over itself" pairs (all.whereAny all down |> .orderBy Sql.Example.a),
    ofOrdered "pairs: not exists over itself" pairs (all.whereNone all up |> .orderBy Sql.Example.a),
    ofOrdered "pairs: exists, the table called sub" pairs (sub.whereAny sub down |> .orderBy Sql.Example.a),
    ofOrdered "pairs: not exists of an exists" pairs
      (sub.whereNone (sub.whereAny sub down) up |> .orderBy Sql.Example.a),
    ofOrdered "pairs: groups by a null key" pairs
      (all.groupBy (Sql.the Sql.Example.b) (Sql.the Sql.Example.a).sum |> .ordered Sql.byKey.ascending),
    ofOrdered "pairs: sums of nulls, bounded" pairs
      (all.groupBy (Sql.the Sql.Example.a) (Sql.the Sql.Example.b).sum
        |> .having .total (Sql.atMost 5)
        |> .ordered Sql.byKey.descending),
    ofOne "pairs: nulls aren't counted" pairs (all.total (Sql.the Sql.Example.b).counted),
    ofOne "pairs: a sum of only nulls" pairs (all.where Sql.Example.b Sql.isNull |> .total (Sql.the Sql.Example.b).sum),
    ofOrdered "pairs: by a total with nulls, descending, limited" pairs
      (all.groupBy (Sql.the Sql.Example.a) (Sql.the Sql.Example.b).greatest
        |> .ordered Sql.byTotal.descending
        |> .thenBy Sql.byKey.ascending
        |> .limit 3),
    ofOne "pairs: any of none" pairs (all.where Sql.Example.a (Sql.atLeast 99) |> .any),
    ofOrdered "pairs: count(*) over a left join" pairs
      (all.leftJoin all down |> .groupBy (Sql.ofLeft Sql.Example.a) Sql.count |> .ordered Sql.byKey.ascending),
    ofOrdered "pairs: counted over a left join" pairs
      (all.leftJoin all down
        |> .groupBy (Sql.ofLeft Sql.Example.a) (Sql.ifAny Sql.Example.a).counted
        |> .ordered Sql.byKey.ascending)
  ]

-- Names the library makes from a row's fields, past the 63 bytes that
-- PostgreSQL keeps of one (SW-8506).

--| A row whose own column's name fits in 63 bytes, being 59 long, and
--| doesn't with `left.` before it.
@[sql]
type Wide = {
  id: Nat,
  parcelsCarriedByTheCouriersOfThisDepotInTheYearCountedAllOf: Nat
}

def Wides.table: Sql.Table (List Wide) Wide := {
  name = "wide",
  shape = Sql.Columns.shape,
  whole = Sql.Columns.whole,
  key = Sql.unique .id,
  rows = rows => rows,
  put = state new => new,
  stored = state new => byComputing
}

def wide: List Wide := [(1, 7), (2, 5), (3, 7)].map ((id, count) =>
  { id, parcelsCarriedByTheCouriersOfThisDepotInTheYearCountedAllOf = count })

--| How many of the rows have a row's count, beside the row.
type WideCounted = { wide: Wide, alike: Nat }

def longNames: List Case :=
  let groups := Sql.Example.table.all.groupBy (Sql.the Sql.Example.b) Sql.Example.longTotals
  let sorted :=
    groups.ordered (Sql.descending .total.parcelsThatWereCarriedByTheCouriersOfThisDepotInTheYearCountedValued)
      |> .thenBy (Sql.descending .total.parcelsThatWereCarriedByTheCouriersOfThisDepotInTheYearCountedAll)
      |> .thenBy Sql.byKey.ascending
  let same: Sql.On Wide Wide := { left = Sql.field .id, right = Sql.field .id }
  let sameCount: Sql.On Wide Wide := {
    left = Sql.field .parcelsCarriedByTheCouriersOfThisDepotInTheYearCountedAllOf,
    right = Sql.field .parcelsCarriedByTheCouriersOfThisDepotInTheYearCountedAllOf
  }
  let joined := Wides.table.all.join Wides.table.all same
  let count := Sql.the .left.parcelsCarriedByTheCouriersOfThisDepotInTheYearCountedAllOf
  let a := Sql.the Sql.Example.a
  [
    ofOrdered "long names: two totals alike in 63 bytes" pairs sorted,
    ofOrdered "long names: one of them chosen" pairs
      (sorted.select
        (Sql.Choice.of ((valued: Nat) => valued)
          |> .with (Sql.the .total.parcelsThatWereCarriedByTheCouriersOfThisDepotInTheYearCountedValued))),
    ofGroups "long names: bounded by one of them" pairs
      (groups.having .total.parcelsThatWereCarriedByTheCouriersOfThisDepotInTheYearCountedValued (Sql.atLeast 1)),
    ofOrdered "long names: seventeen keys" pairs
      (Sql.Example.table.all.groupByAll
        (a, a, a, a, a, a, a, a, a, a, a, a, a, a, a, Sql.the Sql.Example.b, a)
        Sql.count
        |> .ordered
            Sql.byKey.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.first.descending
        |> .thenBy
            Sql.byKey.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.descending),
    ofRows "long names: a field of a join's side" wide
      (joined.select (Sql.Choice.of ((count: Nat) => count) |> .with count)),
    ofGroups "long names: a field of a join's side as a key" wide (joined.groupBy count Sql.count),
    ofOrdered "long names: a row's field with a total beside it" wide
      (Sql.WithTotals.of (wide alike => ({ wide, alike }: WideCounted))
        |> .each .wide Wides.table.all
        |> .with .alike Wides.table.all sameCount Sql.count
        |> .query
        |> .where .wide.parcelsCarriedByTheCouriersOfThisDepotInTheYearCountedAllOf (Sql.atLeast 5)
        |> .ordered (Sql.descending .wide.parcelsCarriedByTheCouriersOfThisDepotInTheYearCountedAllOf)
        |> .thenBy (Sql.ascending .alike))
  ]

-- Generated models, queries and writes

def pick (options: List a) (otherwise: a): {State Nat} a := match options.drop (Random.drawBelow options.length) with
  | [chosen, .._] => chosen
  | [] => otherwise

--| What one kind of generated operation is called, and how one is drawn,
--| given its name in full.
type Kind (op: Type) = { kind: Text, draw: (name: Text) → {State Nat} op }

--| Drawn again until it tells something, a hundred times at most.
def until (tells: op → Bool) (draw: () → {State Nat} op): (tries: Nat) → {State Nat} op
  | Zero => draw ()
  | Succ tries =>
    let one := draw ()
    if tells one then one else until tells draw tries

--| Which turn of the drawing this is: `from` operations were drawn before,
--| and `round` models.
type Turn = { round: Nat := 0, from: Nat := 0 }

--| `count` operations, the kinds taken in turn, so that each is made
--| whatever the seed. Drawn freely, most would be refused before they are
--| sent, or ask for rows that aren't there: two in three times, the first of
--| all included, one is drawn again until it tells something.
def inTurn (kinds: List (Kind op)) (turn: Turn) (count: Nat) (tells: op → Bool) (named: (number: Nat) → Text):
    {State Nat} List (Text, op) :=
  (turn.from ..< turn.from + count).flatMap (number =>
    match kinds.get (number % kinds.length) with
      | None => []
      | Some { kind, draw } =>
        let again := if (turn.round + number / kinds.length) % 3 == 1 then 0 else 100
        [(kind, until tells (() => draw "${named number}, ${kind}") again)])

--| A model's operations: `count` of them, or one of each kind where there are
--| more kinds than that, so that a new kind is always made (SW-8680).
def ofEach (kinds: List (Kind op)) (round count: Nat) (tells: op → Bool) (named: (number: Nat) → Text):
    {State Nat} List (Text, op) :=
  inTurn kinds { round } (Nat.max count kinds.length) tells named

--| A generated case, counted under its kind.
def ofKind (drawn: (Text, Case)): Case := { drawn.snd | kind = Some drawn.fst }

--| Whether a write is saved in this state and changes it.
def changes [auto eq: DecEq db] (state: db) (named: (Text, Sql.Write db)): Bool := match named.snd.apply state with
  | Ok after => after != state
  | Err _ => False

--| Texts a database may treat specially: quotes, a backslash, letters
--| beyond ASCII, the same word in two cases, the empty text, a leading
--| space, `like`'s wildcards, a comment, a line break.
def texts: List Text := ["ada", "bob", "o'brien", "\"quoted\"", "back\\slash", "naïve", "Ada", "日本", "😀", "", " lead",
  "a%_b", "x; --", "two\nlines"]

--| Texts that tell code point order from a dictionary's, and from the
--| order of UTF-16 units: capitals and small letters, accents, a space
--| and punctuation, the empty text, a text that starts another, and
--| characters from U+E000 to U+FFFF beside ones above U+FFFF.
def telling: List Text := ["apple", "Zebra", "zoo", "École", "ecole", "éclair", "a", "ab", "a b", "a-b", "a_b", "",
  " lead", "!bang", "~", "\u{E000}", "\u{FFFF}", "\u{10000}", "\u{10FFFF}", "a\u{FFFF}", "a\u{10000}", "日本", "😀"]

--| Texts with U+0000, which no column holds: compared with, never stored.
def unheld: List Text := ["a\u{0}b", "\u{0}", "ab\u{0}", "~\u{0}", "a\u{0}"]

def largest: Nat := 9223372036854775807

--| Weights with ties and zero, and none so large that a model's weights
--| could sum past bigint: that sum is the database's error, as the library
--| says, and is compared among `heavyCases`.
def weights: List Nat := [0, 5, 20, 500, 1200, 1200, 576460752303423488]

def courierIds: List Nat := [7, 8, largest]

def newCourier (id: Nat) (name: Text): Courier := { id, name }

def newParcel (id: Nat) (tracking owner: Text) (grams: Nat) (courier: Option Nat) (delivered: Bool): Parcel :=
  { id, tracking, owner, grams, courier, delivered }

def newEvent (id parcel: Nat) (kind: Text): Event := { id, parcel, kind }

--| A depot its tables allow: keys distinct, every reference to a row
--| that is there. One in eight has no parcels, and the others have three or
--| more: with one or two, most statements answer the same whatever they mean.
def genDepot (): {State Nat} Depot :=
  let carriers := courierIds.take (Random.drawBelow 4)
  let size := if Random.drawChance 8 then 0 else Random.drawBetween 3 7
  let held := (1 ..= size).map (id =>
    newParcel
      (if id == 6 then largest else id)
      ("T${id}" ++ pick texts "")
      (pick (telling ++ texts) "")
      (pick weights 0)
      (if Random.drawChance 3 then None else pick (carriers.map Some) None)
      (Random.drawChance 2))
  let happened :=
    if held.isEmpty then []
    else
      (1 ..= Random.drawBelow 7).map (id =>
        newEvent id (pick (held.map .id) 1) (pick ["delivered", "sorted", "it's \"here\""] ""))
  { parcels = held, couriers = carriers.map (id => newCourier id (pick texts "")), events = happened }

--| A depot in which there is something to find by each link, and something
--| that may be deleted.
def Depot.isFull (depot: Depot): Bool :=
  let carrying := depot.parcels.filterMap .courier
  let known := depot.events.map .parcel
  !carrying.isEmpty
    ∧ depot.couriers.any (courier => !(courier.id ∈ carrying))
    ∧ !known.isEmpty
    ∧ depot.parcels.any (parcel => !(parcel.id ∈ known))

def someIds: List Nat := [0, 1, 2, 3, 5, largest]

def parcelLeaf (depot: Depot): {State Nat} Sql.Condition Parcel := match Random.drawBelow 17 with
  | 0 => (Sql.is (pick someIds 1)).on (.id)
  | 1 => (Sql.atLeast (pick someIds 1)).on (.id)
  | 2 => (Sql.atMost (pick someIds 1)).on (.id)
  | 3 => (Sql.is (pick weights 0)).on (.grams)
  | 4 => (Sql.atLeast (pick [largest + 1, ..weights] 0)).on (.grams)
  | 5 => (Sql.atMost (pick [largest + 1, ..weights] 0)).on (.grams)
  | 6 => (Sql.is (Some (pick courierIds 7))).on (.courier)
  | 7 => (Sql.is None).on (.courier)
  | 8 => (Sql.isNull.on (.courier))
  | 9 => (Sql.notNull.on (.courier))
  | 10 => (Sql.atLeast (Some (pick [largest + 1, ..courierIds] 7))).on (.courier)
  | 11 => (Sql.atMost None).on (.courier)
  | 12 => (Sql.is (Random.drawChance 2)).on (.delivered)
  | 13 => (Sql.is (pick (["zero\u{0}byte", ..texts] ++ depot.parcels.map .owner) "")).on (.owner)
  | 14 => (Sql.byCodePoint (.owner)).atLeast (pick (telling ++ unheld ++ depot.parcels.map .owner) "")
  | 15 => (Sql.byCodePoint (.owner)).atMost (pick (telling ++ unheld ++ depot.parcels.map .owner) "")
  | _ => (Sql.is (pick (depot.parcels.map .tracking) "T1ada")).on (.tracking)

--| The difference of two of a parcel's numbers, none past `bigint`.
def parcelDifference (): {State Nat} Sql.Expr Parcel Int := match Random.drawBelow 3 with
  | 0 => (Sql.the .grams).minus (Sql.the .id)
  | 1 => (Sql.the .id).minus (Sql.the .grams)
  | _ => (Sql.the .grams).minus (Sql.the .courier).orZero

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
  | 0 => (Sql.is (pick courierIds 7)).on (.id)
  | 1 => (Sql.atLeast (pick courierIds 7)).on (.id)
  | 2 => (Sql.is (pick texts "")).on (.name)
  | 3 => ((Sql.is (pick texts "")).on (.name)).not
  | _ => (Sql.atMost largest).on (.id)

def eventCondition (): {State Nat} Sql.Condition Event := match Random.drawBelow 4 with
  | 0 => (Sql.is (pick ["delivered", "sorted", "it's \"here\""] "")).on (.kind)
  | 1 => (Sql.atMost (pick someIds 1)).on (.parcel)
  | 2 => (Sql.atLeast (pick someIds 1)).on (.id)
  | _ => ((Sql.is "delivered").on (.kind)).not

def parcelOrder (): {State Nat} Sql.Order Parcel := match Random.drawBelow 10 with
  | 8 => (Sql.byCodePoint (.owner)).ascending
  | 9 => (Sql.byCodePoint (.owner)).descending
  | 0 => (Sql.ascending (.grams))
  | 1 => (Sql.descending (.grams))
  | 2 => (Sql.ascending (.courier))
  | 3 => (Sql.descending (.courier))
  | 4 => (Sql.ascending (.delivered))
  | 5 => (Sql.descending (.delivered))
  | 6 => (Sql.ascending (.id))
  | _ => (Sql.descending (.id))

--| The order, perhaps with more orders after it, perhaps limited: ties
--| are left open as often as not.
def finished (sorted: Sql.Ordered Depot Parcel out): {State Nat} Sql.Ordered Depot Parcel out :=
  let second := if Random.drawChance 2 then sorted.thenBy (parcelOrder ()) else sorted
  let keyed := if Random.drawChance 2 then second.thenBy (Sql.ascending (.id)) else second
  if Random.drawChance 2 then keyed.limit (pick [0, 1, 2, 3, 5, largest + 1] 1) else keyed

--| Several totals of a group at once (SW-8453): counts, a sum, numbers and
--| texts that may be null.
type Load = {
  parcels: Nat,
  carried: Nat,
  grams: Option Int,
  courier: Option Int,
  first: Option Text,
  last: Option Text
}

def load: Sql.Total Parcel Load :=
  Sql.Totals.of (parcels carried grams courier first last => { parcels, carried, grams, courier, first, last })
    |> .with .parcels Sql.count
    |> .with .carried (Sql.the .courier).counted
    |> .with .grams (Sql.the .grams).sum
    |> .with .courier (Sql.the .courier).least
    |> .with .first (Sql.byCodePoint .owner).least
    |> .with .last (Sql.byCodePoint .tracking).greatest
    |> .total

--| The groups, perhaps with a condition on their totals.
def bounded (groups: Sql.Groups Depot k Load): {State Nat} Sql.Groups Depot k Load :=
  let word := pick (telling ++ texts ++ unheld) ""
  match Random.drawBelow 9 with
    | 0 => groups.having .total.parcels (Sql.moreThan (Random.drawBelow 3).toInt)
    | 1 =>
      groups.having .total.grams (Sql.atLeast (pick weights 0).toInt)
        |> .having .total.carried (Sql.atMost (Random.drawBelow 2).toInt)
    | 2 => groups.having .total.courier (Sql.is 7).not
    | 3 => groups.havingThat (Sql.isNull.on .total.courier)
    | 4 => groups.havingThat (((Sql.is 0).on .total.carried).or ((Sql.byCodePoint .total.first).atLeast (Some word)))
    | 5 => groups.havingThat ((Sql.byCodePoint .total.first).lessThan (Some word))
    | 6 => groups.havingThat ((Sql.byCodePoint .total.last).atMost (Some word)).not
    | _ => groups

def loadOrder (): {State Nat} Sql.Order (Sql.Group k Load) := match Random.drawBelow 5 with
  | 0 => Sql.descending .total.parcels
  | 1 => Sql.ascending .total.grams
  | 2 => Sql.descending .total.courier
  | 3 => (Sql.byCodePoint .total.first).ascending
  | _ => (Sql.byCodePoint .total.last).descending

--| Up to three orders, none of them a key as often as not: so many rows are
--| level in all of them.
def someOrders (): {State Nat} List (Sql.Order Parcel) := (0 ..< Random.drawBelow 4).map (_ => parcelOrder ())

--| The first parcel of each owner, of each courier (or none), or of those
--| delivered and those not.
def firsts (query: Sql.Query Depot Parcel): {State Nat} Sql.Query Depot Parcel := match Random.drawBelow 3 with
  | 0 => query.firstOfEach (Sql.the .owner) (someOrders ())
  | 1 => query.firstOfEach (Sql.the .courier) (someOrders ())
  | _ => query.firstOfEach (Sql.the .delivered) (someOrders ())

-- Totals of other rows beside each row (SW-8678).

--| A courier with what their parcels come to, in two ways, and a third of
--| other parcels.
type Loaded = { courier: Courier, some: Nat, lightest: Option Int, weight: Int }

--| Some couriers with totals of all, of some and of others of their parcels.
def loaded (couriers: Sql.Query Depot Courier) (some others: Sql.Query Depot Parcel): Sql.Query Depot Loaded :=
  Sql.WithTotals.of (courier some lightest weight => { courier, some, lightest, weight })
    |> .each .courier couriers
    |> .with .some some Depot.carriedBy.fromTarget Sql.count
    |> .with .lightest parcels Depot.carriedBy.fromTarget (Sql.the .grams).least
    |> .with .weight others Depot.carriedBy.fromTarget (Sql.the .grams).sumOrZero
    |> .query

--| A parcel with totals of three tables: its events, its courier (one, or none
--| where it has none), and the parcels that weigh what it does.
type Followed = { parcel: Parcel, events: Nat, couriers: Nat, alike: Nat }

def followed (parcels alike: Sql.Query Depot Parcel)
    (events: Sql.Query Depot Event) (couriers: Sql.Query Depot Courier):
    Sql.Query Depot Followed :=
  Sql.WithTotals.of (parcel events couriers alike => { parcel, events, couriers, alike })
    |> .each .parcel parcels
    |> .with .events events Depot.eventOf.fromTarget Sql.count
    |> .with .couriers couriers Depot.carriedBy.toTarget Sql.count
    |> .with .alike alike { left = Sql.field .grams, right = Sql.field .grams } Sql.count
    |> .query

def queryKinds (depot: Depot): List (Kind Case) :=
  let narrowed := () => parcels.whereThat (parcelCondition depot 2)
  let carriers := () => couriers.whereThat (courierCondition ())
  let happened := () => events.whereThat (eventCondition ())
  let firstsOf := () => firsts (narrowed ())
  let loads := () => loaded (carriers ()) (narrowed ()) (narrowed ())
  let follows := () => followed (narrowed ()) (narrowed ()) (happened ()) (carriers ())
  [
    { kind = "where", draw = name => ofQuery name depot (narrowed ()) },
    { kind = "where twice", draw = name => ofQuery name depot ((narrowed ()).whereThat (parcelCondition depot 1)) },
    { kind = "sorted", draw = name => ofOrdered name depot (finished ((narrowed ()).ordered (parcelOrder ()))) },
    { kind = "sorted, every row", draw = name => ofOrdered name depot (finished (parcels.ordered (parcelOrder ()))) },
    {
      kind = "ordered",
      draw = name =>
        let ordered := if Random.drawChance 2 then (narrowed ()).orderBy (.grams) else (narrowed ()).orderBy (.courier)
        let keyed := if Random.drawChance 2 then ordered.thenBy (Sql.ascending (.id)) else ordered
        ofOrdered name depot (if Random.drawChance 2 then keyed.limit (Random.drawBelow 5) else keyed)
    },
    { kind = "join", draw = name => ofFrom name depot ((narrowed ()).join (carriers ()) Depot.carriedBy.toTarget) },
    {
      kind = "left join",
      draw = name => ofFrom name depot ((narrowed ()).leftJoin (carriers ()) Depot.carriedBy.toTarget)
    },
    {
      kind = "left join, by the null side",
      draw = name =>
        let joined := (narrowed ()).leftJoin couriers Depot.carriedBy.toTarget
        let sorted :=
          if Random.drawChance 2 then joined.ordered (Sql.ifAny (.id)).descending
          else joined.ordered (Sql.ifAny (.id)).ascending
        let keyed := if Random.drawChance 2 then sorted.thenBy (Sql.ofLeft (.id)).ascending else sorted
        ofOrdered name depot (if Random.drawChance 2 then keyed.limit (pick [0, 1, 2, 3, 5, largest + 1] 1) else keyed)
    },
    {
      kind = "loads, counted",
      draw = name =>
        ofOrdered name depot
          (couriers.leftJoin (narrowed ()) Depot.carriedBy.fromTarget
            |> .groupBy (Sql.ofLeft (.id)) (Sql.ifAny (.id)).counted
            |> .ordered Sql.byKey.ascending)
    },
    {
      kind = "loads, count(*), bounded",
      draw = name =>
        ofGroups name depot
          (couriers.leftJoin (narrowed ()) Depot.carriedBy.fromTarget
            |> .groupBy (Sql.ofLeft (.id)) Sql.count
            |> .having .total (Sql.atMost (Random.drawBelow 3).toInt))
    },
    {
      kind = "exists events",
      draw = name => ofQuery name depot ((narrowed ()).whereAny (happened ()) Depot.eventOf.fromTarget)
    },
    {
      kind = "not exists events",
      draw = name => ofQuery name depot ((narrowed ()).whereNone (happened ()) Depot.eventOf.fromTarget)
    },
    {
      kind = "not exists courier",
      draw = name => ofQuery name depot ((narrowed ()).whereNone (carriers ()) Depot.carriedBy.toTarget)
    },
    {
      kind = "events of some parcels",
      draw = name =>
        ofOrdered name depot
          ((happened ()).whereAny (narrowed ()) Depot.eventOf.toTarget |> .ordered (Sql.descending (.id)))
    },
    { kind = "count", draw = name => ofOne name depot ((narrowed ()).total Sql.count) },
    { kind = "sum", draw = name => ofOne name depot ((narrowed ()).total (Sql.the (.grams)).sum) },
    { kind = "sum or zero", draw = name => ofOne name depot ((narrowed ()).total (Sql.the (.grams)).sumOrZero) },
    { kind = "least", draw = name => ofOne name depot ((narrowed ()).total (Sql.the (.grams)).least) },
    {
      kind = "greatest of a column with nulls",
      draw = name => ofOne name depot ((narrowed ()).total (Sql.the (.courier)).greatest)
    },
    {
      kind = "counted, a column with nulls",
      draw = name => ofOne name depot ((narrowed ()).total (Sql.the (.courier)).counted)
    },
    {
      kind = "by owner, count",
      draw = name => ofGroups name depot ((narrowed ()).groupBy (Sql.the (.owner)) Sql.count)
    },
    {
      kind = "by owner, sum, bounded",
      draw = name =>
        ofGroups name depot
          ((narrowed ()).groupBy (Sql.the (.owner)) (Sql.the (.grams)).sum
            |> .having .total (Sql.atLeast (pick weights 0).toInt))
    },
    {
      kind = "by tracking, least",
      draw = name => ofGroups name depot ((narrowed ()).groupBy (Sql.the (.tracking)) (Sql.the (.grams)).least)
    },
    {
      kind = "by courier, count, nulls first",
      draw = name =>
        ofOrdered name depot ((narrowed ()).groupBy (Sql.the (.courier)) Sql.count |> .ordered Sql.byKey.descending)
    },
    {
      kind = "by delivered, least",
      draw = name =>
        ofOrdered name depot
          ((narrowed ()).groupBy (Sql.the (.delivered)) (Sql.the (.grams)).least |> .ordered Sql.byKey.ascending)
    },
    {
      kind = "by courier, by total, limited",
      draw = name =>
        ofOrdered name depot
          ((narrowed ()).groupBy (Sql.the (.courier)) Sql.count
            |> .ordered Sql.byTotal.descending
            |> .thenBy Sql.byKey.ascending
            |> .limit (Random.drawBelow 4))
    },
    { kind = "any", draw = name => ofOne name depot (narrowed ()).any },
    {
      kind = "two values of each",
      draw = name =>
        ofRows name depot
          ((narrowed ()).select
            (Sql.Choice.of ((owner: Text) (courier: Option Nat) => (owner, courier))
              |> .with (Sql.the (.owner))
              |> .with (Sql.the (.courier))))
    },
    {
      kind = "joined to itself on weight",
      draw = name =>
        ofOrdered name depot
          ((narrowed ()).join parcels { left = Sql.field (.grams), right = Sql.field (.grams) }
            |> .ordered (Sql.ofLeft (.id)).ascending
            |> .thenBy (Sql.ofRight (.id)).descending)
    },
    {
      kind = "one value, sorted by others",
      draw = name =>
        ofOrdered name depot
          (finished
            ((narrowed ()).ordered (parcelOrder ())
              |> .select (Sql.Choice.of ((grams: Nat) => grams) |> .with (Sql.the (.grams)))))
    },
    {
      kind = "several totals by owner",
      draw = name => ofGroups name depot (bounded ((narrowed ()).groupBy (Sql.the .owner) load))
    },
    {
      kind = "several totals by courier",
      draw = name => ofGroups name depot (bounded ((narrowed ()).groupBy (Sql.the .courier) load))
    },
    {
      kind = "several totals by courier and whether delivered, in order",
      draw = name =>
        ofOrdered name depot
          (bounded ((narrowed ()).groupByAll (Sql.the .courier, Sql.the .delivered) load)
            |> .ordered (loadOrder ())
            |> .thenBy (loadOrder ()))
    },
    { kind = "several totals of all", draw = name => ofOne name depot ((narrowed ()).total load) },
    { kind = "the first of each", draw = name => ofQuery name depot (firstsOf ()) },
    {
      kind = "the first of each, then narrowed",
      draw = name => ofQuery name depot ((firstsOf ()).whereThat (parcelCondition depot 1))
    },
    {
      kind = "the first of each, joined",
      draw = name => ofFrom name depot ((firstsOf ()).leftJoin (carriers ()) Depot.carriedBy.toTarget)
    },
    {
      kind = "the first of each that has an event",
      draw = name => ofQuery name depot ((firstsOf ()).whereAny (happened ()) Depot.eventOf.fromTarget)
    },
    {
      kind = "the first of each, sorted",
      draw = name => ofOrdered name depot (finished ((firstsOf ()).ordered (parcelOrder ())))
    },
    {
      kind = "the first of each, grouped",
      draw = name => ofGroups name depot ((firstsOf ()).groupBy (Sql.the .delivered) load)
    },
    { kind = "totals beside each courier", draw = name => ofQuery name depot (loads ()) },
    { kind = "totals beside each parcel", draw = name => ofQuery name depot (follows ()) },
    {
      kind = "totals beside each, bounded",
      draw = name =>
        let query := (loads ()).where .some (Sql.atLeast (Random.drawBelow 2))
        ofQuery name depot
          (if Random.drawChance 2 then query.where .lightest Sql.notNull
           else query.whereThat (((Sql.the .weight).minus (Sql.the .some)).passes (Sql.atLeast 1)))
    },
    {
      kind = "totals beside each, sorted",
      draw = name =>
        let sorted :=
          if Random.drawChance 2 then (loads ()).ordered (Sql.descending .lightest)
          else (loads ()).ordered ((Sql.the .weight).minus (Sql.the .courier.id)).ascending
        ofOrdered name depot (if Random.drawChance 2 then sorted.thenBy (Sql.ascending .courier.id) else sorted)
    },
    {
      kind = "totals beside the first of each, joined",
      draw = name =>
        ofFrom name depot
          (followed (firstsOf ()) parcels (happened ()) couriers
            |> .leftJoin (carriers ()) (Depot.carriedBy.toTarget.within .parcel))
    },
    {
      kind = "totals beside each, by whether there are events",
      draw = name => ofQuery name depot ((follows ()).whereAny events (Depot.eventOf.fromTarget.within .parcel))
    },
    {
      kind = "totals beside each, totalled",
      draw = name => ofOne name depot ((follows ()).total (Sql.the .alike).sum)
    },
    {
      kind = "totals beside each, grouped",
      draw = name => ofGroups name depot ((follows ()).groupBy (Sql.the .events) (Sql.the .alike).greatest)
    }
  ]

--| A parcel that points at a courier, whether or not it is there, or at none.
def genParcel (depot: Depot) (pointing: Bool): {State Nat} Parcel :=
  newParcel
    (pick [1, 2, 3, 8, 9, largest] 1)
    (pick (depot.parcels.map .tracking ++ ["new", "new'er", "zero\u{0}byte"]) "new")
    (pick texts "")
    (pick [largest + 1, ..weights] 0)
    (if pointing then pick [Some 7, Some 8, Some 99] None else None)
    (Random.drawChance 2)

--| Each column that can be set, and a value for it.
def parcelChanges (depot: Depot): List (Kind (Sql.Change Parcel)) := [
  { kind = "whether delivered", draw = _ => Sql.to (.delivered) (Random.drawChance 2) },
  { kind = "a weight", draw = _ => Sql.to (.grams) (pick [largest + 1, ..weights] 0) },
  { kind = "a courier", draw = _ => Sql.to (.courier) (pick [None, Some 7, Some 8, Some 99] None) },
  { kind = "a tracking", draw = _ => Sql.to (.tracking) (pick (depot.parcels.map .tracking ++ ["new"]) "new") },
  { kind = "a key", draw = _ => Sql.to (.id) (pick [1, 2, 9, largest] 9) },
  { kind = "an owner", draw = _ => Sql.to (.owner) (pick texts "") }
]

--| Any one of the kinds.
def anyOf (kinds: List (Kind op)) (otherwise: op): {State Nat} op :=
  match kinds.get (Random.drawBelow kinds.length) with
    | Some one => one.draw one.kind
    | None => otherwise

def simpleWriteKinds (depot: Depot): List (Kind (Sql.Write Depot)) :=
  let change := () => anyOf (parcelChanges depot) (Sql.to (.delivered) True)
  let some := () => parcelCondition depot 1
  [
    { kind = "insert a parcel", draw = _ => Parcels.table.insert (genParcel depot False) },
    { kind = "insert a parcel that points at a courier", draw = _ => Parcels.table.insert (genParcel depot True) },
    {
      kind = "insert a courier",
      draw = _ => Couriers.table.insert (newCourier (pick [7, 8, 9, 10] 9) (pick texts ""))
    },
    {
      kind = "insert an event, which points at a parcel",
      draw = _ => Events.table.insert (newEvent (pick [1, 2, 50] 50) (pick [1, 2, 3, 99] 1) (pick texts ""))
    },
    for one in parcelChanges depot => {
      kind = "set ${one.kind}",
      draw = name =>
        let changed := one.draw name
        Parcels.table.setThat [changed] (some ())
    },
    {
      kind = "set two columns",
      draw = _ =>
        let first := change ()
        let second := change ()
        Parcels.table.setThat [first, second] (some ())
    },
    {
      kind = "set where there is a parcel",
      draw = _ =>
        let one := change ()
        Parcels.table.setExistingThat [one] (some ())
    },
    { kind = "change a parcel", draw = _ => Parcels.table.change (genParcel depot (Random.drawChance 2)) },
    {
      kind = "change a parcel that must be there",
      draw = _ => Parcels.table.changeExisting (genParcel depot (Random.drawChance 2))
    },
    { kind = "put in a parcel", draw = _ => Parcels.table.insertOrChange (genParcel depot (Random.drawChance 2)) },
    {
      kind = "put in a courier",
      draw = _ => Couriers.table.insertOrChange (newCourier (pick [7, 8, 9, 10] 9) (pick texts ""))
    },
    { kind = "delete parcels", draw = _ => Parcels.table.deleteThat (some ()) },
    { kind = "delete parcels, one at least", draw = _ => Parcels.table.deleteExistingThat (some ()) },
    { kind = "delete couriers", draw = _ => Couriers.table.deleteThat (courierCondition ()) },
    { kind = "delete couriers, one at least", draw = _ => Couriers.table.deleteExistingThat (courierCondition ()) },
    { kind = "delete events", draw = _ => Events.table.deleteThat (eventCondition ()) }
  ]

def writeKinds (depot: Depot): List (Kind (Text, Sql.Write Depot)) :=
  let simple := simpleWriteKinds depot
  let any := () =>
    match simple.get (Random.drawBelow simple.length) with
      | Some one => (one.kind, one.draw one.kind)
      | None => ("nothing", Events.table.deleteThat (eventCondition ()))
  [
    for one in simple => { kind = one.kind, draw = name => (name, one.draw name) },
    {
      kind = "two writes in one transaction",
      draw = name =>
        let (first, write) := any ()
        let (second, next) := any ()
        ("${name}: ${first}, then ${second}", write.then next)
    }
  ]

-- Edges: statements whose values a database can't hold, and writes that
-- clash each way.

def edges (state: Depot): List Case := [
  ofQuery "edge: a zero byte in a condition's text" state (ownedBy "zero\u{0}byte"),
  ofQuery "edge: a number past bigint in a condition" state (parcels.where (.grams) (Sql.atLeast (largest + 1))),
  ofGroups "edge: a bound past bigint on a sum" state
    (parcels.groupBy (Sql.the (.owner)) (Sql.the (.grams)).sum |> .having .total (Sql.atLeast (largest.toInt + 1))),
  ofQuery "edge: not a zero byte" state (parcels.where (.owner) (Sql.is "zero\u{0}byte").not),
  ofQuery "edge: at most a number past bigint, and not a courier past it" state
    (parcels.whereThat
      (((Sql.atMost (largest + 1)).on (.grams)).and ((Sql.atLeast (Some (largest + 1))).on (.courier)).not)),
  ofGroups "edge: a bound past bigint from above" state
    (parcels.groupBy (Sql.the (.owner)) (Sql.the (.grams)).sum |> .having .total (Sql.atMost (largest.toInt + 1))),
  ofOrdered "edge: a limit past bigint" state (parcels.orderBy (.id) |> .limit (largest + 1)),
  ofOrdered "edge: by the courier's name if any, nulls last" state
    (parcels.leftJoin couriers Depot.carriedBy.toTarget |> .ordered (Sql.ifAny (.name)).byCodePoint.ascending),
  ofOrdered "edge: by the courier's name if any, nulls first" state
    (parcels.leftJoin couriers Depot.carriedBy.toTarget |> .ordered (Sql.ifAny (.name)).byCodePoint.descending),
  ofOrdered "edge: groups by a name that may be null, nulls last" state
    (parcels.leftJoin couriers Depot.carriedBy.toTarget
      |> .groupBy (Sql.ifAny (.name)) Sql.count
      |> .ordered Sql.byKey.byCodePoint.ascending),
  ofOrdered "edge: groups by a name that may be null, nulls first" state
    (parcels.leftJoin couriers Depot.carriedBy.toTarget
      |> .groupBy (Sql.ifAny (.name)) Sql.count
      |> .ordered Sql.byKey.byCodePoint.descending),
  ofOrdered "edge: owners in order, each with its parcels" state
    (parcels.groupBy (Sql.the (.owner)) Sql.count |> .ordered Sql.byKey.byCodePoint.ascending),
  ofQuery "edge: text with a quote and a backslash" state (ownedBy "o'brien\\"),
  ofQuery "edge: equal to null is never true" state (parcels.whereIs (.courier) None),
  ofQuery "edge: nor is its opposite" state (parcels.where (.courier) (Sql.is None).not),
  ofQuery "edge: but 'is not true' is" state (parcels.whereThat ((Sql.is None).on (.courier)).notTrue)
]

def fixedWrites: List (Text, Sql.Write Depot) := [
  ("a new parcel", Parcels.table.insert (newParcel 6 "SW6" "cy" 5 None False)),
  ("a parcel whose key is taken", Parcels.table.insert (newParcel 1 "SW9" "cy" 5 None False)),
  ("a parcel whose tracking is taken", Parcels.table.insert (newParcel 6 "SW1" "cy" 5 None False)),
  ("a parcel whose courier isn't there", Parcels.table.insert (newParcel 6 "SW6" "cy" 5 (Some 99) False)),
  (
    "a parcel whose key is taken and whose courier isn't there",
    Parcels.table.insert (newParcel 1 "SW9" "cy" 5 (Some 99) False)
  ),
  ("a parcel changed to a courier that isn't there", Parcels.table.change (newParcel 2 "SW2" "bo" 20 (Some 99) False)),
  ("a courier with parcels renumbered", Couriers.table.set [Sql.to (.id) 70] (.id) (Sql.is 7)),
  ("a parcel with a zero byte", Parcels.table.insert (newParcel 6 "SW\u{0}6" "cy" 5 None False)),
  ("a parcel heavier than bigint", Parcels.table.insert (newParcel 6 "SW6" "cy" (largest + 1) None False)),
  ("a parcel at bigint's top", Parcels.table.insert (newParcel largest "SW6" "cy" largest None False)),
  (
    "delivered, with its event",
    Parcels.table.set [Sql.to (.delivered) True] (.id) (Sql.is 4)
      |> .then (Events.table.insert (newEvent 5 4 "delivered"))
  ),
  (
    "delivered, but the parcel isn't there",
    Parcels.table.set [Sql.to (.delivered) True] (.id) (Sql.is 9)
      |> .then (Events.table.insert (newEvent 5 9 "delivered"))
  ),
  (
    "an insert, then one that clashes: neither",
    Couriers.table.insert (newCourier 10 "Tortoise") |> .then (Couriers.table.insert (newCourier 7 "Swift"))
  ),
  ("a courier with parcels deleted", Couriers.table.delete (.id) (Sql.is 7)),
  ("a courier with none deleted", Couriers.table.delete (.id) (Sql.is 9)),
  ("a parcel with events deleted", Parcels.table.delete (.id) (Sql.is 3)),
  ("a parcel without deleted", Parcels.table.delete (.id) (Sql.is 4)),
  ("every event deleted", Events.table.delete (.id) (Sql.atLeast 0)),
  ("a tracking set to one that is taken", Parcels.table.set [Sql.to (.tracking) "SW1"] (.id) (Sql.is 2)),
  ("a tracking set to its own", Parcels.table.set [Sql.to (.tracking) "SW1"] (.id) (Sql.is 1)),
  ("one tracking set on two rows", Parcels.table.set [Sql.to (.tracking) "SW9"] (.owner) (Sql.is "ada")),
  ("one tracking set on no rows", Parcels.table.set [Sql.to (.tracking) "SW1"] (.owner) (Sql.is "zed")),
  ("a key moved from under its events", Parcels.table.set [Sql.to (.id) 30] (.id) (Sql.is 3)),
  ("a key moved, with no events", Parcels.table.set [Sql.to (.id) 40] (.id) (Sql.is 4)),
  ("a key moved onto another", Parcels.table.set [Sql.to (.id) 1] (.id) (Sql.is 4)),
  ("a courier set to one that isn't there", Parcels.table.set [Sql.to (.courier) (Some 99)] (.id) (Sql.is 1)),
  ("a weight set past bigint", Parcels.table.set [Sql.to (.grams) (largest + 1)] (.id) (Sql.is 1)),
  ("a parcel changed", Parcels.table.change (newParcel 2 "SW2" "o'brien" 0 (Some 9) False)),
  ("a parcel changed to a tracking that is taken", Parcels.table.change (newParcel 2 "SW1" "ada" 20 None True)),
  ("a parcel that isn't there changed", Parcels.table.change (newParcel 60 "SW60" "ada" 20 None True)),
  (
    "a parcel that must be there changed, and isn't",
    Parcels.table.changeExisting (newParcel 60 "SW60" "ada" 20 None True)
  ),
  ("a parcel that must be there changed", Parcels.table.changeExisting (newParcel 2 "SW2" "bo" 0 None False)),
  ("a parcel that must be there deleted", Parcels.table.deleteExisting (.id) (Sql.is 4)),
  ("a parcel that must be there deleted, and isn't", Parcels.table.deleteExisting (.id) (Sql.is 9)),
  ("a courier with parcels that must be there deleted", Couriers.table.deleteExisting (.id) (Sql.is 7)),
  ("a parcel set to what it held", Parcels.table.setExisting [Sql.to (.owner) "ada"] (.id) (Sql.is 1)),
  (
    "a tracking that is taken set on a parcel that isn't there",
    Parcels.table.setExisting [Sql.to (.tracking) "SW1"] (.id) (Sql.is 9)
  ),
  (
    "delivered, but the parcel that must be there isn't: no event",
    Parcels.table.setExisting [Sql.to (.delivered) True] (.id) (Sql.is 9)
      |> .then (Events.table.insert (newEvent 5 4 "delivered"))
  ),
  (
    "an event, then a parcel that must be there and isn't: neither",
    Events.table.insert (newEvent 5 4 "delivered")
      |> .then (Parcels.table.setExisting [Sql.to (.delivered) True] (.id) (Sql.is 9))
  ),
  ("a new parcel put in", Parcels.table.insertOrChange (newParcel 6 "SW6" "cy" 5 (Some 7) False)),
  ("a parcel put in as it is", Parcels.table.insertOrChange (newParcel 1 "SW1" "ada" 20 None True)),
  ("a parcel with events put in over itself", Parcels.table.insertOrChange (newParcel 3 "SW3b" "o'brien" 0 None True)),
  (
    "a new parcel put in with a tracking that is taken",
    Parcels.table.insertOrChange (newParcel 6 "SW1" "cy" 5 None False)
  ),
  ("a parcel put in with another's tracking", Parcels.table.insertOrChange (newParcel 2 "SW1" "cy" 5 None False)),
  (
    "a parcel put in whose courier isn't there",
    Parcels.table.insertOrChange (newParcel 2 "SW2" "cy" 5 (Some 99) False)
  ),
  (
    "a parcel put in with another's tracking and a courier that isn't there",
    Parcels.table.insertOrChange (newParcel 2 "SW1" "cy" 5 (Some 99) False)
  ),
  (
    "a parcel put in heavier than bigint",
    Parcels.table.insertOrChange (newParcel 2 "SW2" "cy" (largest + 1) None False)
  ),
  ("a parcel put in with a zero byte", Parcels.table.insertOrChange (newParcel 2 "SW\u{0}2" "cy" 5 None False)),
  ("a courier with parcels put in under another name", Couriers.table.insertOrChange (newCourier 7 "Tortoise")),
  (
    "a courier put in twice in one transaction",
    Couriers.table.insertOrChange (newCourier 10 "Tortoise")
      |> .then (Couriers.table.insertOrChange (newCourier 10 "Swift"))
  ),
  (
    "a courier put in, then an insert that clashes: neither",
    Couriers.table.insertOrChange (newCourier 7 "Tortoise") |> .then (Couriers.table.insert (newCourier 7 "Swift"))
  ),
  ("one column set twice", Parcels.table.set [Sql.to (.grams) 1, Sql.to (.grams) 2] (.id) (Sql.is 1)),
  (
    "a parcel that isn't there changed to a tracking that is taken",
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
  ofOrdered "bigint's top, read back and sorted" heavy
    (parcels.ordered (Sql.descending (.grams)) |> .thenBy (Sql.ascending (.id))),
  ofOne "the greatest at bigint's top" heavy (parcels.total (Sql.the (.grams)).greatest),
  -- A sum is sent cast to bigint, and the library says that one past it is the database's error.
  { ofOne "a sum past bigint is an error" heavy (parcels.total (Sql.the (.grams)).sum) | orError = Some "22003" },
  { ofGroups "and so is a group's" heavy (parcels.groupBy (Sql.the (.owner)) (Sql.the (.grams)).sum) |
    orError = Some "22003"
  }
]

-- Sums and differences of two columns (SW-8606), at the edges of `bigint`, and
-- of `integer` columns past the edge of theirs.

@[sql]
type Amount = {
  id: Nat,
  total: Nat,
  paid: Nat,
  change: Int,
  less: Option Nat,
  small: Nat
}

def Amounts.table: Sql.Table (List Amount) Amount := {
  name = "amounts",
  shape = Sql.Columns.shape,
  whole = Sql.Columns.whole,
  key = Sql.unique .id,
  rows = rows => rows,
  put = state new => new,
  stored = state new => byComputing
}

def smallest: Int := -9223372036854775808

def amounts: List Amount := [
  { id = 1, total = largest, paid = 0, change = 0, less = None, small = 2147483647 },
  { id = 2, total = 0, paid = largest, change = -1, less = Some largest, small = 2147483647 },
  { id = 3, total = largest, paid = largest, change = smallest, less = Some 0, small = 0 },
  { id = 4, total = 3, paid = 5, change = 7, less = Some 2, small = 1 },
  { id = 5, total = 5, paid = 3, change = -7, less = None, small = 2147483647 },
  { id = 6, total = 5, paid = 3, change = 0, less = Some 9, small = 5 }
]

def amountTables: List Text := ["drop table if exists amounts",
  "create table amounts (id bigint primary key, total bigint not null, paid bigint not null, change bigint not null, less bigint, small integer not null)"]

def amountCases: List Case :=
  let all := Amounts.table.all
  let left := (Sql.the .total).minus (Sql.the .paid)
  let known := (Sql.the .less).minus (Sql.the .less)
  let after := left.minus (Sql.the .less).orZero
  let modest := all.where .id (Sql.atLeast 4)
  let same: Sql.On Amount Amount := { left = Sql.field .paid, right = Sql.field .total }
  let joined := modest.leftJoin modest same
  let unmatched := (Sql.the .left.total).minus (Sql.ifAny .id).orZero
  let grouped := modest.groupByAll (Sql.the .total, Sql.the .paid) (Sql.the .less).sumOrZero
  let past := (one: Case) => ({ one | orError = Some "22003" }: Case)
  [
    ofRows "amounts: differences and doubled small ones, chosen" amounts
      (all.select
        (Sql.Choice.of ((id: Nat) (left: Int) (known: Option Int) (small: Int) => (id, left, known, small))
          |> .with (Sql.the .id)
          |> .with left
          |> .with known
          |> .with ((Sql.the .small).plus (Sql.the .small)))),
    ofOrdered "amounts: by what is left" amounts (all.ordered left.ascending),
    ofOrdered "amounts: by what is left, the most first" amounts
      (all.ordered left.descending |> .thenBy (Sql.ascending .id) |> .limit 4),
    ofOrdered "amounts: by a difference that may be null" amounts (all.ordered known.descending),
    for bound in [0, 1, 2, -2, largest.toInt, -largest.toInt, smallest, largest.toInt + 1, smallest - 1], (word,
      check) in [
      ("at least", Sql.atLeast bound),
      ("at most", Sql.atMost bound),
      ("more than", Sql.moreThan bound),
      ("less than", Sql.lessThan bound),
      ("is", Sql.is bound),
      ("isn't", (Sql.is bound).not)
    ] => ofQuery "amounts: what is left, ${word} ${bound}" amounts (all.whereThat (left.passes check)),
    ofQuery "amounts: a null difference passes no test" amounts (all.whereThat (known.passes (Sql.atLeast (Some 0)))),
    ofQuery "amounts: nor its opposite" amounts (all.whereThat (known.passes (Sql.atLeast (Some 0)).not)),
    ofQuery "amounts: nulls found" amounts (all.whereThat (known.passes Sql.isNull)),
    ofOrdered "amounts: grouped by what is left" amounts
      (all.groupBy left Sql.count |> .having .total (Sql.atLeast 1) |> .ordered Sql.byKey.ascending),
    ofOne "amounts: what is left in all" amounts (all.total left.sum),
    ofOne "amounts: the least left" amounts (all.total left.least),
    ofOne "amounts: the differences that aren't null" amounts (all.total known.counted),
    ofQuery "amounts: the most left of each" amounts (all.firstOfEach (Sql.the .small) [left.descending]),
    ofOrdered "amounts: three terms, a null being nothing" amounts (modest.ordered after.ascending),
    ofOrdered "amounts: of a left join's sides" amounts
      (joined.ordered unmatched.ascending |> .thenBy (Sql.ofLeft .id).ascending),
    ofOrdered "amounts: of a group's key and its total" amounts
      (grouped.ordered (Sql.byKey.first.minus Sql.byTotal).ascending),
    for one in amounts => ofAfter
      "amounts: after ${one.id}, by a difference that may be null"
      amounts
      (all.ordered known.ascending |> .thenBy left.descending |> .thenBy (Sql.ascending .id))
      one,
    -- Past bigint's range: the database's error, and never another number.
    past
      (ofOrdered "amounts: a sum past bigint" amounts (all.ordered ((Sql.the .total).plus (Sql.the .paid)).ascending)),
    past
      (ofQuery "amounts: a difference below bigint" amounts
        (all.whereThat (((Sql.the .change).minus (Sql.the .total)).passes (Sql.lessThan 0)))),
    past
      (ofQuery "amounts: a sum compared with a number past bigint" amounts
        (all.whereThat (((Sql.the .total).plus (Sql.the .paid)).passes (Sql.atLeast (largest.toInt + 1))))),
    past
      (ofQuery "amounts: a sum past bigint, in rows left out" amounts
        (modest.whereThat (((Sql.the .total).plus (Sql.the .paid)).passes (Sql.is 8))))
  ]

--| An amount with totals of the amounts that point at it: through a column
--| that may be null, and through one that is never.
type Tallied = {
  amount: Amount,
  count: Nat,
  change: Option Int,
  total: Int,
  less: Option Int,
  most: Option Int
}

def tallied (rows others: Sql.Query (List Amount) Amount) (on: Sql.On Amount Amount): Sql.Query (List Amount) Tallied :=
  Sql.WithTotals.of (amount count change total less most => { amount, count, change, total, less, most })
    |> .each .amount rows
    |> .with .count others on Sql.count
    |> .with .change others on (Sql.the .change).sum
    |> .with .total others on (Sql.the .total).sumOrZero
    |> .with .less others on (Sql.the .less).sum
    |> .with .most others on (Sql.the .paid).greatest
    |> .query

--| Totals beside each row (SW-8678) at the edges: no rows, only nulls to add
--| up, nulls on either side of what goes together, and sums past `bigint`.
def talliedCases: List Case :=
  let all := Amounts.table.all
  let modest := all.where .id (Sql.atLeast 4)
  let none := all.where .id (Sql.is 99)
  let at := (left right: Sql.Field Amount) => ({ left, right }: Sql.On Amount Amount)
  let (toLess, fromLess, alike) := (
    at (Sql.field .id) (Sql.field .less),
    at (Sql.field .less) (Sql.field .id),
    at (Sql.field .small) (Sql.field .small)
  )
  let past := (one: Case) => ({ one | orError = Some "22003" }: Case)
  let left := (Sql.the .amount.total).minus (Sql.the .total)
  [
    ofQuery "tallied: by a column that may be null" amounts (tallied all all toLess),
    ofQuery "tallied: from a column that may be null" amounts (tallied all all fromLess),
    ofQuery "tallied: of no rows" amounts (tallied all none alike),
    ofQuery "tallied: beside no rows" amounts (tallied none all alike),
    ofQuery "tallied: alike, some of them" amounts (tallied all modest alike),
    ofOrdered "tallied: by the difference with a total" amounts
      ((tallied all modest alike).ordered left.descending |> .thenBy (Sql.ascending .amount.id) |> .limit 4),
    ofOrdered "tallied: by a total that may be null" amounts
      ((tallied all all toLess).ordered (Sql.descending .most) |> .thenBy (Sql.ascending .amount.id)),
    for one in (tallied modest modest alike).run amounts => ofAfter
      "tallied: after ${one.amount.id}, by the difference with a total"
      amounts
      ((tallied modest modest alike).ordered left.ascending |> .thenBy (Sql.ascending .amount.id))
      one,
    past (ofQuery "tallied: a sum past bigint" amounts (tallied all all alike)),
    past
      (ofQuery "tallied: a sum past bigint, beside rows left out" amounts
        ((tallied all all alike).where .amount.id (Sql.is 4)))
  ]

-- Numbers the database makes (`Sql.Made`, `Sql.Add`): notes whose `id` is
-- an identity column, and tags, each keyed by a note's number. A note may
-- be about a tag, and then points at it.

@[sql]
type Note = { id: Nat, label: Text, weight: Nat, about: Option Nat }

@[sql]
type Tag = { note: Nat, word: Text }

type Ledger = { notes: List Note, tags: List Tag }

instance Ledger.blank: Blank Ledger := { blank = { notes = [], tags = [] } }

def Ledger.about: Sql.Link Ledger Note Tag := Sql.link .notes .about (to := .tags) (key := .note)

--| No note's number is one more than a multiple of three. The rule holds for
--| neither the least number nor the greatest, and only the program keeps it:
--| the database makes such a number and it is used up.
def Notes.table: Sql.Table Ledger Note :=
  Sql.table .notes (key := .id)
    |> .withMade .id
    |> .withUnique .label
    |> .refersBy Ledger.about
    |> .withCheck "not_one_over" (.id % 3 != 1) (readsNumber := True)

def Tags.table: Sql.Table Ledger Tag := Sql.table .tags (key := .note) |> .referredToBy Ledger.about

def Notes.made: Sql.Made Ledger Note := Notes.table.makes (.id)

def madeTables: List Text := ["drop table if exists notes, tags",
  "create table tags (note bigint primary key, word text not null)",
  "create table notes (id bigint generated always as identity primary key, label text not null unique, weight bigint not null, about bigint references tags (note))"]

--| Tags in the way of numbers the database is about to make: an add that
--| goes on to tag its note with its own number clashes there, after the
--| number was made, so the number is used up and the next is past a gap.
def tagsInTheWay: List Tag :=
  [{ note = 3, word = "third" }, { note = 4, word = "fourth" }, { note = 9, word = "ninth" }]

--| An add: a note alone, or with a write before or after it in one
--| transaction. Labels repeat, so some clash; some values no column can hold.
def addKinds: List (Kind (Text, Sql.Add Ledger)) :=
  let note := (about: Option Nat) =>
    let label :=
      if Random.drawChance 2 then "note ${Random.drawBelow 1000}"
      else pick ["a", "b", "c", "d", "o'brien", "zero\u{0}byte"] "a"
    let weight := pick [0, 5, largest, largest + 1] 0
    Notes.made.insert (id => { id, label, weight, about })
  let word := () => pick ["red", "", "zero\u{0}byte"] "red"
  [
    { kind = "add a note", draw = name => (name, note None) },
    { kind = "add a note about a tag, which it points at", draw = name => (name, note (Some (pick [3, 4, 5, 9] 3))) },
    {
      kind = "add a note and its tag",
      draw = name =>
        let said := word ()
        (name, (note None).then (key => Tags.table.insert { note = key, word = said }))
    },
    {
      kind = "add a note and a tag of another",
      draw = name =>
        let said := word ()
        let other := Random.drawBelow 100
        (name, (note None).then (key => Tags.table.insert { note = other, word = said }))
    },
    {
      kind = "insert a tag, then add a note about it",
      draw = name =>
        let tag := { note = Random.drawBelow 100, word = word () }
        (name, (Tags.table.insert tag).thenAdd (note (Some tag.note)))
    }
  ]

--| The first adds of all, so their numbers are 1 and 2. The difference of the
--| second is known ([`known`]).
def fixedAdds: List (Text, Sql.Add Ledger) := [
  (
    "an add whose number, 1, is against the rule",
    Notes.made.insert (id => { id, label = "early", weight = 0, about = None })
  ),
  (
    "an add, then a tag that is taken, then one that can't be held",
    Notes.made.insert (id => { id, label = "early", weight = 0, about = None })
      |> .then (_ => Tags.table.insert { note = 3, word = "third" })
      |> .then (key => Tags.table.insert { note = key, word = "zero\u{0}byte" })
  )
]

--| Whether the add is saved with a number that no rule of the tables and no
--| tag is against. The database makes another, so this is only likely.
def addSaves (state: Ledger) (named: (Text, Sql.Add Ledger)): Bool := (named.snd.apply 1001 state).isOk

-- Text in order. A parcel for each telling text, as its owner, and two
-- that share one.

def words: Depot := {
  parcels = (telling ++ ["apple"]).withIndex.map ((index, owner) =>
    newParcel (index + 1) "W${index}" owner index None False),
  couriers = [],
  events = []
}

def wordCases: List Case :=
  let owner := Sql.byCodePoint (.owner)
  [
    ofOrdered "words: by code point" words (parcels.ordered owner.ascending),
    ofOrdered "words: by code point, the last first" words
      (parcels.ordered owner.descending |> .thenBy (Sql.ascending (.id))),
    ofOrdered "words: the first five" words
      (parcels.ordered owner.ascending |> .thenBy (Sql.descending (.id)) |> .limit 5),
    ofOrdered "words: each owner's parcels, owners in order" words
      (parcels.groupBy (Sql.the (.owner)) Sql.count |> .ordered Sql.byKey.byCodePoint.descending),
    ofOne "words: the first of all" words (parcels.total owner.least),
    ofOne "words: the last of all" words (parcels.total owner.greatest),
    ofOne "words: the first of none" words (ownedBy "nobody" |> .total owner.least),
    ofGroups "words: the first tracking of each owner" words
      (parcels.groupBy (Sql.the (.owner)) (Sql.byCodePoint (.tracking)).least),
    for text in telling ++ unheld => ofQuery "words: at least ${[text]}" words (parcels.whereThat (owner.atLeast text)),
    for text in telling ++ unheld => ofQuery "words: at most ${[text]}" words (parcels.whereThat (owner.atMost text)),
    for text in unheld => ofQuery "words: not at least ${[text]}" words (parcels.whereThat (owner.atLeast text).not)
  ]

-- Text searched, and a value that is one of several (SW-8450): names in many
-- scripts in a column that is never null and one that may be.

@[sql]
type Name = { id: Nat, name: Text, nick: Option Text, met: Option Date }

type Guests = { names: List Name, calls: List Name }

instance Guests.blank: Blank Guests := { blank = { names = [], calls = [] } }

def Names.table: Sql.Table Guests Name := Sql.table .names (key := .id)

--| A second table of the same rows, to join to.
def Calls.table: Sql.Table Guests Name := Sql.table .calls (key := .id)

def nameTables: List Text := ["drop table if exists names, calls",
  "create table names (id bigint primary key, name text not null, nick varchar, met date)",
  "create table calls (id bigint primary key, name text not null, nick varchar, met date)"]

--| What a name can be made of: quotes, `like`'s wildcards, a backslash, an
--| array's brackets and commas, letters of both cases in several scripts,
--| the characters whose case is odd (`ß`, `ẞ`, `ſ`, the Kelvin sign, the
--| three sigmas, the Turkish `İ` and `ı`, a titlecase `ǅ`), `é` as one
--| character and as two, a lone combining accent, right-to-left letters,
--| Cherokee, Deseret (above U+FFFF), emoji, one with a joiner.
def syllables: List Text := ["a", "A", "s", "S", "ſ", "k", "K", "\u{212A}", "i", "I", "İ", "ı", "ß", "ẞ", "ss", "é",
  "É", "e\u{301}", "E\u{301}", "\u{301}", "ñ", "Ñ", "σ", "ς", "Σ", "ί", "Ί", "\u{390}", "\u{1FD3}", "ж", "Ж", "Ё", "ё",
  "ա", "Ա", "ა", "Ა", "Ꭰ", "ꭰ", "\u{10400}", "\u{10428}", "ǅ", "Ǆ", "ǆ", "שלום", "م", "日本", "ＡＢ", "ａｂ", "😀",
  "👩\u{200D}🚀", "%", "_", "\\", "'", "\"", "{", "}", ",", "NULL", " ", "\n", "0", "\u{FFFF}", "\u{10FFFF}"]

def genText (most: Nat): {State Nat} Text :=
  Text.concat ((0 ..< Random.drawBelow (most + 1)).map (_ => pick syllables "x"))

--| A few days, for `Sql.isIn` of a day.
def someDays: List Date := [Date.of 1 1 1, Date.of 1999 12 31, Date.of 2026 12 25]

def genName (id: Nat): {State Nat} Name :=
  { id, name = genText 5, nick = perhaps (() => genText 3), met = perhaps (() => pick someDays (Date.of 2000 2 29)) }

def genGuests (): {State Nat} Guests := { names = (1 ..= 12).map genName, calls = (1 ..= 5).map genName }

--| A text to look for: made up, a piece of a stored one, a stored one with
--| every letter's case changed where it can be, or one no column holds.
def genPart (stored: List Text): {State Nat} Text :=
  let one := pick stored "x"
  match Random.drawBelow 6 with
    | 0 => genText 2
    | 1 => one
    | 2 => one.drop (Random.drawBelow 3) |> .take (Random.drawBelow 4)
    | 3 => Text.fromList (one.toList.map (char => pick char.foldCase.unfoldCase char.foldCase))
    | 4 => one.take 2 |> .foldCase
    | _ => if Random.drawChance 4 then pick unheld "" else ""

--| The tests of a text, by their names.
def searches [auto worded: Sql.Worded a]: List (Text, Text → Sql.Test a) := [
  ("contains", Sql.contains),
  ("starts with", Sql.startsWith),
  ("contains, ignoring case,", Sql.containsIgnoringCase),
  ("starts with, ignoring case,", Sql.startsWithIgnoringCase),
  ("is, ignoring case,", Sql.isIgnoringCase)
]

--| The test for a part of a stored text, or for its opposite, and what to call it.
def searchFor (stored: List Text) (what: Text) (check: Text → Sql.Test a): {State Nat} (Text, Sql.Test a) :=
  let part := genPart stored
  if Random.drawChance 4 then ("not: ${what} ${[part]}", (check part).not) else ("${what} ${[part]}", check part)

--| One of the tests of a text.
def genSearch [auto worded: Sql.Worded a] (stored: List Text): {State Nat} (Text, Sql.Test a) :=
  let (what, check) := pick searches ("contains", Sql.contains)
  searchFor stored what check

--| Up to four of the options, or none.
def some (options: List a): {State Nat} List a :=
  (0 ..< Random.drawBelow 5).flatMap (_ => options.drop (Random.drawBelow (options.length + 1)) |> .take 1)

def perhapsNot (check: Sql.Test a): {State Nat} Sql.Test a := if Random.drawChance 3 then check.not else check

def searchKinds (guests: Guests): List (Kind Case) :=
  let all := Names.table.all
  let stored := guests.names.map .name ++ guests.names.filterMap .nick
  -- The calls that a name is joined to.
  let calls := () =>
    let (what, check) := genSearch stored
    let ids := some [1, 2, 3, 4, 5]
    ("those of ${ids} whose name ${what}", Calls.table.all |> .where .id (Sql.isIn ids) |> .where .name check)
  let same: Sql.On Name Name := { left = Sql.field .id, right = Sql.field .id }
  [
    for (what, check) in searches => {
      kind = "names, name ${what}",
      draw = name =>
        let (said, passes) := searchFor stored what check
        ofQuery "${name} ${said}" guests (all.where .name passes)
    },
    for (what, check) in searches => {
      kind = "names, nick ${what}",
      draw = name =>
        let (said, passes) := searchFor stored what check
        ofQuery "${name} ${said}" guests (all.where .nick passes)
    },
    {
      kind = "names, id is in",
      draw = name =>
        ofQuery name guests (all.where .id (perhapsNot (Sql.isIn (some [1, 2, 3, 99, largest, largest + 1]))))
    },
    {
      kind = "names, name is in",
      draw = name => ofQuery name guests (all.where .name (perhapsNot (Sql.isIn (some (stored ++ unheld)))))
    },
    {
      kind = "names, nick is in",
      draw = name =>
        let nicks := [None, None, ..guests.names.map .nick] ++ unheld.map Some
        ofQuery name guests (all.where .nick (perhapsNot (Sql.isIn (some nicks))))
    },
    {
      kind = "names, met is in",
      draw = name =>
        let days := [None, ..(someDays ++ unheldDays).map Some]
        ofQuery name guests (all.where .met (perhapsNot (Sql.isIn (some days))))
    },
    {
      kind = "names, days with one of these counts",
      draw = name =>
        let counts := some [1, 2, 3, 4]
        ofGroups "${name}: ${counts}" guests (all.groupBy (Sql.the .met) Sql.count |> .having .total (Sql.isIn counts))
    },
    {
      kind = "names, joined to some calls",
      draw = name =>
        let (said, right) := calls ()
        ofFrom "${name}, ${said}" guests (all.join right same)
    },
    {
      kind = "names, left-joined to some calls",
      draw = name =>
        let (said, right) := calls ()
        ofFrom "${name}, ${said}" guests (all.leftJoin right same)
    }
  ]

--| Texts of 30 characters that Unicode folds to others, all of them in order,
--| with what they fold to beside them.
def folding: Guests :=
  let chars := Char.foldRuns.flatMap ((first, last, step, _) =>
    ((0 ..= last - first).filter (past => past % step == 0)).filterMap (past => Char.fromNat (first + past)))
  {
    names = (chars.chunksOf 30).withIndex.map ((index, some) =>
      { id = index + 1, name = Text.fromList some, nick = Some (Text.fromList (some.map .foldCase)), met = None }),
    calls = []
  }

--| Each found by its letters folded, as they are, and by a few of them.
def foldingCases: List Case := folding.names.flatMap (row =>
  [
    ofQuery
      "folding ${row.id}: by what it folds to"
      folding
      (Names.table.all.where .name (Sql.isIgnoringCase row.name.foldCase)),
    ofQuery
      "folding ${row.id}: what it folds to, by itself"
      folding
      (Names.table.all.where .nick (Sql.startsWithIgnoringCase row.name)),
    ofQuery
      "folding ${row.id}: a few"
      folding
      (Names.table.all.where .name (Sql.containsIgnoringCase (row.name.foldCase.drop 7 |> .take 3)))
  ])

--| A name of each syllable between two letters, and no other.
def eachSyllable: Guests := {
  names = syllables.withIndex.map ((index, syllable) =>
    { id = index + 1, name = "x${syllable}y", nick = Some syllable, met = None }),
  calls = []
}

--| Each syllable looked for by itself, and beside a text that no row has.
def syllableCases: List Case := syllables.flatMap (syllable =>
  [
    ofQuery "syllable ${[syllable]}: contained" eachSyllable (Names.table.all.where .name (Sql.contains syllable)),
    ofQuery
      "syllable ${[syllable]}: contained, ignoring case"
      eachSyllable
      (Names.table.all.where .name (Sql.containsIgnoringCase syllable)),
    ofQuery "syllable ${[syllable]}: started with" eachSyllable (Names.table.all.where .nick (Sql.startsWith syllable)),
    ofQuery
      "syllable ${[syllable]}: one of two"
      eachSyllable
      (Names.table.all.where .name (Sql.isIn ["x${syllable}y", "none"])),
    ofQuery
      "syllable ${[syllable]}: neither of two"
      eachSyllable
      (Names.table.all.where .nick (Sql.isIn [Some "none", Some syllable]).not)
  ])

--| More values than a statement can have parameters.
def many: Case := ofQuery "names: an id of 70,000" folding (Names.table.all.where .id (Sql.isIn (3 ..< 70003)))

-- Moments and days: visits, each beginning at a moment no other does.

@[sql]
type Visit = {
  id: Nat,
  began: Instant,
  day: Date,
  ended: Option Instant,
  due: Option Date
}

type Diary = { visits: List Visit }

instance Diary.blank: Blank Diary := { blank = { visits = [] } }

def Visits.table: Sql.Table Diary Visit := Sql.table .visits (key := .id) |> .withUnique .began

def visits: Sql.Query Diary Visit := Visits.table.all

def visitTables: List Text := ["drop table if exists visits",
  "create table visits (id bigint primary key, began timestamptz not null unique, day date not null, ended timestamptz, due date)"]

def newVisit (id: Nat) (began: Instant) (day: Date) (ended: Option Instant) (due: Option Date): Visit :=
  { id, began, day, ended, due }

--| Days where a calendar can go wrong: the ends of the years a column
--| holds, of 1969, of the leap years and of those that aren't, and the
--| days other calendars skipped in 1582.
def telltaleDays: List Date := [
  Date.of 1 1 1,
  Date.of 1 12 31,
  Date.of 1582 10 4,
  Date.of 1582 10 10,
  Date.of 1900 2 28,
  Date.of 1900 3 1,
  Date.of 1969 12 31,
  Date.of 1970 1 1,
  Date.of 2000 2 29,
  Date.of 2024 2 29,
  Date.of 2024 3 1,
  Date.of 9999 12 31
]

--| Days no column holds: compared with, never stored.
def unheldDays: List Date := [Date.of 0 12 31, Date.of (-44) 3 15, Date.of 10000 1 1]

def firstOf (day: Date): Instant := Instant.at day 0 0 0

def lastOf (day: Date): Instant := Instant.at day 23 59 59 (microsecond := 999999)

--| Each telltale day's first moment, its last microsecond, and three
--| moments whose fractions of a second end in zeros or are a microsecond
--| apart.
def telltaleMoments: List Instant := telltaleDays.flatMap (day =>
  [
    firstOf day,
    lastOf day,
    Instant.at day 12 0 0 (microsecond := 500000),
    Instant.at day 12 0 0 (microsecond := 120),
    Instant.at day 12 0 0 (microsecond := 121)
  ])

--| The next microsecond.
def justAfter (moment: Instant): Instant := moment.plus (Duration.ofMicros 1)

--| The microsecond before.
def justBefore (moment: Instant): Instant := moment.minus (Duration.ofMicros 1)

def unheldMoments: List Instant := [lastOf (Date.of 0 12 31), firstOf (Date.of 10000 1 1), firstOf (Date.of (-44) 3 15)]

--| A telltale day, or any day of the years 1 to 9999.
def genDay (): {State Nat} Date :=
  if Random.drawChance 2 then pick telltaleDays (Date.of 2024 2 29)
  else (Date.of 1 1 1).addDays (Random.drawBelow 3652059).toInt

--| The first and the last moment a column holds.
def firstHeld: Instant := firstOf (Date.of 1 1 1)

def lastHeld: Instant := lastOf (Date.of 9999 12 31)

--| How far from an end of what a column holds: a few microseconds, or
--| anything up to two days.
def genNear (): {State Nat} Duration :=
  if Random.drawChance 2 then Duration.ofMicros (Random.drawBelow 4)
  else Duration.ofMicros (Random.drawBelow 172800 * 1000000 + Random.drawBelow 1000000)

--| A telltale moment, one close to either end of the years 1 to 9999, or
--| any microsecond of them.
def genMoment (): {State Nat} Instant := match Random.drawBelow 8 with
  | 0 => firstHeld.plus (genNear ())
  | 1 => lastHeld.minus (genNear ())
  | 2 | 3 | 4 => pick telltaleMoments (Instant.ofMicros 0)
  | _ =>
    let start := firstOf (genDay ())
    let seconds := Random.drawBelow 86400
    start.plus (Duration.ofMicros (seconds * 1000000 + Random.drawBelow 1000000))

def perhaps (draw: () → {State Nat} a): {State Nat} Option a := if Random.drawChance 3 then None else Some (draw ())

--| A diary its table allows: no two visits begin at one moment. Some
--| end a microsecond after they began, or as they began at the last
--| moment a column holds; some end as another begins, and some are due on
--| another's day.
def genDiary (): {State Nat} Diary :=
  let drawn := (1 ..= Random.drawBelow 10).map (id =>
    let began := genMoment ()
    let ended :=
      if Random.drawChance 3 then Some (if began == lastHeld then began else justAfter began) else perhaps genMoment
    newVisit id began (genDay ()) ended (perhaps genDay))
  let visits := drawn.foldLeft [] (kept visit => if kept.any (.began == visit.began) then kept else kept ++ [visit])
  let begins := visits.map .began
  let days := visits.map .day
  {
    visits = visits.map (visit =>
      let ended := if Random.drawChance 4 then Some (pick begins visit.began) else visit.ended
      let due := if Random.drawChance 3 then Some (pick days visit.day) else visit.due
      { visit | ended, due })
  }

--| A moment to compare with: often one that is stored, or its neighbour a
--| microsecond away, and at times one no column holds.
def askedMoment (diary: Diary): {State Nat} Instant :=
  let stored := diary.visits.map .began ++ diary.visits.filterMap .ended
  match Random.drawBelow 8 with
    | 0 => pick unheldMoments (Instant.ofMicros 0)
    | 1 | 2 => justAfter (pick stored (Instant.ofMicros 0))
    | 3 | 4 => justBefore (pick stored (Instant.ofMicros 0))
    | 5 => genMoment ()
    | _ => pick stored (Instant.ofMicros 0)

def askedDay (diary: Diary): {State Nat} Date :=
  let stored := diary.visits.map .day ++ diary.visits.filterMap .due
  match Random.drawBelow 6 with
    | 0 => pick unheldDays (Date.of 1970 1 1)
    | 1 => (pick stored (Date.of 1970 1 1)).addDays 1
    | 2 => (pick stored (Date.of 1970 1 1)).addDays (-1)
    | 3 => genDay ()
    | _ => pick stored (Date.of 1970 1 1)

def visitLeaf (diary: Diary): {State Nat} Sql.Condition Visit := match Random.drawBelow 18 with
  | 14 => (Sql.dayOf (.began)).passes (Sql.is (askedDay diary))
  | 15 => (Sql.dayOf (.began)).passes (Sql.atMost (askedDay diary))
  | 16 => (Sql.dayOf (.ended)).passes (Sql.is (Some (askedDay diary)))
  | 17 => (Sql.dayOf (.ended)).passes (Sql.atLeast (Some (askedDay diary)))
  | 0 => (Sql.is (askedMoment diary)).on (.began)
  | 1 => (Sql.atLeast (askedMoment diary)).on (.began)
  | 2 => (Sql.atMost (askedMoment diary)).on (.began)
  | 3 => (Sql.is (askedDay diary)).on (.day)
  | 4 => (Sql.atLeast (askedDay diary)).on (.day)
  | 5 => (Sql.atMost (askedDay diary)).on (.day)
  | 6 => (Sql.is (Some (askedMoment diary))).on (.ended)
  | 7 => (Sql.atLeast (Some (askedMoment diary))).on (.ended)
  | 8 => (Sql.atMost (Some (askedMoment diary))).on (.ended)
  | 9 => (Sql.is (Some (askedDay diary))).on (.due)
  | 10 => (Sql.atLeast (Some (askedDay diary))).on (.due)
  | 11 => (Sql.atMost (Some (askedDay diary))).on (.due)
  | 12 => Sql.isNull.on (.ended)
  | _ => Sql.notNull.on (.due)

def visitCondition (diary: Diary): (depth: Nat) → {State Nat} Sql.Condition Visit
  | Zero => visitLeaf diary
  | Succ depth =>
    match Random.drawBelow 6 with
      | 0 => (visitCondition diary depth).not
      | 1 => (visitCondition diary depth).and (visitCondition diary depth)
      | 2 => (visitCondition diary depth).or (visitCondition diary depth)
      | 3 => (visitCondition diary depth).notTrue
      | _ => visitLeaf diary

def visitOrder (): {State Nat} Sql.Order Visit := match Random.drawBelow 8 with
  | 0 => Sql.ascending (.began)
  | 1 => Sql.descending (.began)
  | 2 => Sql.ascending (.day)
  | 3 => Sql.descending (.day)
  | 4 => Sql.ascending (.ended)
  | 5 => Sql.descending (.ended)
  | 6 => Sql.ascending (.due)
  | _ => Sql.descending (.due)

def visitQueryKinds (diary: Diary): List (Kind Case) :=
  let narrowed := () => visits.whereThat (visitCondition diary 2)
  [
    { kind = "visits, where", draw = name => ofQuery name diary (narrowed ()) },
    {
      kind = "visits, sorted",
      draw = name =>
        let sorted := (narrowed ()).ordered (visitOrder ()) |> .thenBy (visitOrder ())
        ofOrdered name diary (if Random.drawChance 2 then sorted.limit (Random.drawBelow 5) else sorted)
    },
    { kind = "visits, sorted, every row", draw = name => ofOrdered name diary (visits.ordered (visitOrder ())) },
    {
      kind = "visits, by day, counted",
      draw = name =>
        ofOrdered name diary ((narrowed ()).groupBy (Sql.the (.day)) Sql.count |> .ordered Sql.byKey.descending)
    },
    {
      kind = "visits, by the moment it ended, counted",
      draw = name =>
        ofOrdered name diary ((narrowed ()).groupBy (Sql.the (.ended)) Sql.count |> .ordered Sql.byKey.ascending)
    },
    {
      kind = "visits, one begins as another ends",
      draw = name =>
        ofQuery name diary (visits.whereAny (narrowed ()) { left = Sql.field (.began), right = Sql.field (.ended) })
    },
    {
      kind = "visits, joined by day",
      draw = name => ofFrom name diary ((narrowed ()).join visits { left = Sql.field (.day), right = Sql.field (.due) })
    },
    {
      kind = "visits, the due ones, counted",
      draw = name => ofOne name diary ((narrowed ()).total (Sql.the (.due)).counted)
    },
    {
      kind = "visits, two values of each",
      draw = name =>
        ofRows name diary
          ((narrowed ()).select
            (Sql.Choice.of ((ended: Option Instant) (day: Date) => (ended, day))
              |> .with (Sql.the (.ended))
              |> .with (Sql.the (.day))))
    },
    {
      kind = "visits, by the day it began, counted",
      draw = name =>
        ofOrdered name diary ((narrowed ()).groupBy (Sql.dayOf (.began)) Sql.count |> .ordered Sql.byKey.ascending)
    },
    {
      kind = "visits, by the day it ended, the latest beginning",
      draw = name =>
        ofOrdered name diary
          ((narrowed ()).groupBy (Sql.dayOf (.ended)) (Sql.the (.began)).greatest |> .ordered Sql.byTotal.descending)
    },
    {
      kind = "visits, by day, the earliest end past a bound",
      draw = name =>
        ofGroups name diary
          ((narrowed ()).groupBy (Sql.the (.day)) (Sql.the (.ended)).least
            |> .having .total (Sql.atLeast (askedMoment diary)))
    },
    {
      kind = "visits, the earliest beginning",
      draw = name => ofOne name diary ((narrowed ()).total (Sql.the (.began)).least)
    },
    {
      kind = "visits, the latest end",
      draw = name => ofOne name diary ((narrowed ()).total (Sql.the (.ended)).greatest)
    },
    {
      kind = "visits, the latest day due",
      draw = name => ofOne name diary ((narrowed ()).total (Sql.the (.due)).greatest)
    },
    {
      kind = "visits, the first day one ended on",
      draw = name => ofOne name diary ((narrowed ()).total (Sql.dayOf (.ended)).least)
    },
    {
      kind = "visits, sorted by the day it ended",
      draw = name =>
        ofOrdered name diary ((narrowed ()).ordered (Sql.dayOf (.ended)).descending |> .thenBy (Sql.ascending (.began)))
    },
    {
      kind = "visits, the days it began and ended",
      draw = name =>
        ofRows name diary
          ((narrowed ()).select
            (Sql.Choice.of ((began: Date) (ended: Option Date) => (began, ended))
              |> .with (Sql.dayOf (.began))
              |> .with (Sql.dayOf (.ended))))
    },
    {
      kind = "visits, the days it began, sorted by the moment",
      draw = name =>
        ofOrdered name diary
          (visits.ordered (Sql.ascending (.began))
            |> .limit (Random.drawBelow 6)
            |> .select
              (Sql.Choice.of ((id: Nat) (began: Date) => (id, began))
                |> .with (Sql.the (.id))
                |> .with (Sql.dayOf (.began))))
    }
  ]

--| A visit to write: at times begun when another did, or with a value no
--| column holds.
def genVisit (diary: Diary): {State Nat} Visit :=
  newVisit
    (Random.drawBelow 14)
    (askedMoment diary)
    (askedDay diary)
    (perhaps (() => askedMoment diary))
    (perhaps (() => askedDay diary))

def visitChanges (diary: Diary): List (Kind (Sql.Change Visit)) := [
  { kind = "the moment it began", draw = _ => Sql.to (.began) (askedMoment diary) },
  { kind = "its day", draw = _ => Sql.to (.day) (askedDay diary) },
  { kind = "the moment it ended", draw = _ => Sql.to (.ended) (perhaps (() => askedMoment diary)) },
  { kind = "the day it is due", draw = _ => Sql.to (.due) (perhaps (() => askedDay diary)) }
]

def visitWriteKinds (diary: Diary): List (Kind (Text, Sql.Write Diary)) := [
  { kind = "visits, insert", draw = name => (name, Visits.table.insert (genVisit diary)) },
  { kind = "visits, change", draw = name => (name, Visits.table.change (genVisit diary)) },
  { kind = "visits, put in", draw = name => (name, Visits.table.insertOrChange (genVisit diary)) },
  { kind = "visits, delete", draw = name => (name, Visits.table.deleteThat (visitCondition diary 1)) },
  for one in visitChanges diary => {
    kind = "visits, set ${one.kind}",
    draw = name =>
      let changed := one.draw name
      (name, Visits.table.setThat [changed] (visitCondition diary 1))
  }
]

--| A visit for each telltale moment, on its day.
def telltale: Diary := {
  visits = telltaleMoments.withIndex.map ((index, moment) =>
    newVisit index moment moment.date (if index % 3 == 0 then None else Some moment) (Some moment.date))
}

def telltaleCases: List Case := [
  ofOrdered "telltale: by moment" telltale (visits.orderBy (.began)),
  ofOrdered "telltale: by moment that may be null, the last first" telltale (visits.ordered (Sql.descending (.ended))),
  ofOrdered "telltale: by day" telltale (visits.orderBy (.day)),
  ofOrdered "telltale: days, counted" telltale
    (visits.groupBy (Sql.the (.day)) Sql.count |> .ordered Sql.byKey.ascending),
  for moment in telltaleMoments ++ unheldMoments => ofQuery
    "telltale: at least ${moment}"
    telltale
    (visits.where (.began) (Sql.atLeast moment)),
  for moment in telltaleMoments ++ unheldMoments => ofQuery
    "telltale: is ${moment}"
    telltale
    (visits.whereIs (.began) moment),
  ofOrdered "telltale: by the day of the moment, counted" telltale
    (visits.groupBy (Sql.dayOf (.began)) Sql.count |> .ordered Sql.byKey.ascending),
  ofOrdered "telltale: by the day of a moment that may be null, the earliest" telltale
    (visits.groupBy (Sql.dayOf (.ended)) (Sql.the (.began)).least |> .ordered Sql.byKey.descending),
  ofOne "telltale: the earliest" telltale (visits.total (Sql.the (.began)).least),
  ofOne "telltale: the latest" telltale (visits.total (Sql.the (.began)).greatest),
  ofOne "telltale: the last day due" telltale (visits.total (Sql.the (.due)).greatest),
  ofOne "telltale: the first day" telltale (visits.total (Sql.dayOf (.ended)).least),
  ofOne "telltale: the earliest of no moments" telltale
    (visits.where (.ended) Sql.isNull |> .total (Sql.the (.ended)).least),
  for day in telltaleDays ++ unheldDays => ofQuery
    "telltale: began on ${day}"
    telltale
    (visits.whereThat ((Sql.dayOf (.began)).passes (Sql.is day))),
  for day in telltaleDays => ofQuery
    "telltale: began on ${day}, by its range"
    telltale
    (visits.where (.began) (Sql.atLeast (firstOf day)) |> .where (.began) (Sql.atLeast (firstOf (day.addDays 1))).not),
  -- A microsecond, and a day, either side of what is stored: a coarser order would differ here.
  for moment in telltaleMoments => ofQuery
    "telltale: at least the microsecond after ${moment}"
    telltale
    (visits.where (.began) (Sql.atLeast (justAfter moment))),
  for moment in telltaleMoments => ofQuery
    "telltale: ended at most the microsecond before ${moment}"
    telltale
    (visits.where (.ended) (Sql.atMost (Some (justBefore moment)))),
  for day in telltaleDays => ofQuery
    "telltale: at least the day after ${day}"
    telltale
    (visits.where (.day) (Sql.atLeast (day.addDays 1))),
  for day in telltaleDays ++ unheldDays => ofQuery
    "telltale: at most ${day}"
    telltale
    (visits.where (.day) (Sql.atMost day)),
  for day in unheldDays => ofQuery "telltale: not at most ${day}" telltale (visits.where (.day) (Sql.atMost day).not)
]

--| What another program can store that the library can't read, as the
--| moment a visit began and as its day, and the column each is refused by.
def strangers: List (Text, Text, Text) := [
  ("infinity", "2024-02-29", "visits.began"),
  ("-infinity", "2024-02-29", "visits.began"),
  ("0044-03-15 12:00:00+00 BC", "2024-02-29", "visits.began"),
  ("10000-01-01 00:00:00+00", "2024-02-29", "visits.began"),
  ("294276-12-31 23:59:59.999999+00", "2024-02-29", "visits.began"),
  ("2024-02-29 12:00:00+00", "infinity", "visits.day"),
  ("2024-02-29 12:00:00+00", "-infinity", "visits.day"),
  ("2024-02-29 12:00:00+00", "0001-12-31 BC", "visits.day"),
  ("2024-02-29 12:00:00+00", "5874897-12-31", "visits.day")
]

--| The visits, none of which may be read: the answer has to be a refusal
--| that names the column.
def Case.unread (name column: Text): Case :=
  let expected := "a refusal that names ${column}"
  {
    name,
    statement = visits.statement,
    expected,
    tells = True,
    judge = answer =>
      match readRows visits.read answer with
        | Err why if why.startsWith "${column}: " => None
        | Err why => Some (expected, "refused: ${why}")
        | Ok found => Some (expected, "read: ${found}")
  }

-- Columns unique together: places, with constraints of three columns, of
-- two and of one, and booths, whose key is two columns.

@[sql]
type Place = {
  id: Nat,
  hall: Nat,
  row: Option Nat,
  seat: Nat,
  ticket: Option Nat,
  code: Option Nat
}

@[sql]
type Booth = { hall: Nat, number: Nat, size: Nat, code: Option Nat }

--| A shift at a booth, which the database keeps two checks on, one of them
--| unknown, and so passed, while the end is null.
@[sql]
type Shift = { id: Nat, hall: Nat, starts: Nat, ends: Option Nat }

type House = { places: List Place, booths: List Booth, shifts: List Shift }

instance House.blank: Blank House := { blank = { places = [], booths = [], shifts = [] } }

def Places.table: Sql.Table House Place :=
  Sql.table .places (key := .id)
    |> .withUniqueAll (.hall, .row) (more := [Sql.field .seat])
    |> .withUniqueAll (.seat, .ticket)
    |> .withUnique .code

def Booths.table: Sql.Table House Booth :=
  { Sql.table .booths (key := .hall) | key = Sql.uniqueAll (.hall, .number), unique = [Sql.uniqueAll (.size, .code)] }

def Shifts.table: Sql.Table House Shift :=
  Sql.table .shifts (key := .id)
    |> .withUniqueAll (.hall, .starts)
    |> .withCheck "ends_after_start" (shift => shift.ends.all (ends => shift.starts < ends))
    |> .withCheck "hall_one_early" (shift => shift.hall != 1 || shift.starts < 4)

def houseTables: List Text := ["drop table if exists places, booths, shifts",
  "create table shifts (id bigint primary key, hall bigint not null, starts bigint not null, ends bigint, unique (hall, starts), constraint ends_after_start check (starts < ends), constraint hall_one_early check (hall <> 1 or starts < 4))",
  "create table places (id bigint primary key, hall bigint not null, \"row\" bigint, seat bigint not null, ticket bigint, code bigint unique, unique (hall, \"row\", seat), unique (seat, ticket))",
  "create table booths (hall bigint not null, number bigint not null, size bigint not null, code bigint, primary key (hall, number), unique (size, code))"]

--| A number from 1 to `most`: few, so that rows often meet.
def small (most: Nat): {State Nat} Nat := Random.drawBelow most + 1

def genPlace (id: Nat): {State Nat} Place := {
  id,
  hall = small 3,
  row = perhaps (() => small 2),
  seat = small 3,
  ticket = perhaps (() => small 4),
  code = if Random.drawChance 3 then Some (small 9) else None
}

def genBooth (): {State Nat} Booth :=
  { hall = small 3, number = small 3, size = small 3, code = perhaps (() => small 4) }

def genShift (id: Nat): {State Nat} Shift := { id, hall = small 3, starts = small 6, ends = perhaps (() => small 8) }

--| A house its tables allow: each drawn row is kept if it breaks no rule and
--| clashes with none before it.
def genHouse (): {State Nat} House :=
  let places := (1 ..= Random.drawBelow 9).map genPlace
  let booths := (1 ..= Random.drawBelow 8).map (_ => genBooth ())
  let shifts := (1 ..= Random.drawBelow 9).map genShift
  let start: House := { places = [], booths = [], shifts = [] }
  let seated := places.foldLeft start (house place => (Places.table.insert place).leaves house)
  let open := booths.foldLeft seated (house booth => (Booths.table.insert booth).leaves house)
  shifts.foldLeft open (house shift => (Shifts.table.insert shift).leaves house)

def placeCondition: (depth: Nat) → {State Nat} Sql.Condition Place
  | Zero =>
    (match Random.drawBelow 9 with
      | 0 => (Sql.is (small 8)).on .id
      | 1 => (Sql.atLeast (small 8)).on .id
      | 2 => (Sql.is (small 3)).on .hall
      | 3 => (Sql.is (Some (small 2))).on .row
      | 4 => Sql.isNull.on .row
      | 5 => (Sql.is (small 3)).on .seat
      | 6 => (Sql.atMost (Some (small 4))).on .ticket
      | 7 => (Sql.is (Some (small 9))).on .code
      | _ => (Sql.atLeast 1).on .id)
  | Succ depth =>
    match Random.drawBelow 5 with
      | 0 => (placeCondition depth).not
      | 1 => (placeCondition depth).and (placeCondition depth)
      | 2 => (placeCondition depth).or (placeCondition depth)
      | _ => placeCondition depth

def boothCondition: (depth: Nat) → {State Nat} Sql.Condition Booth
  | Zero =>
    (match Random.drawBelow 6 with
      | 0 => (Sql.is (small 3)).on .hall
      | 1 => (Sql.is (small 3)).on .number
      | 2 => (Sql.is (small 3)).on .size
      | 3 => (Sql.atMost (Some (small 4))).on .code
      | 4 => Sql.isNull.on .code
      | _ => (Sql.atLeast 1).on .hall)
  | Succ depth =>
    match Random.drawBelow 5 with
      | 0 => (boothCondition depth).not
      | 1 | 2 => (boothCondition depth).and (boothCondition depth)
      | 3 => (boothCondition depth).or (boothCondition depth)
      | _ => boothCondition depth

def shiftCondition: (depth: Nat) → {State Nat} Sql.Condition Shift
  | Zero =>
    (match Random.drawBelow 6 with
      | 0 | 1 => (Sql.is (small 8)).on .id
      | 2 => (Sql.is (small 3)).on .hall
      | 3 => (Sql.atLeast (small 6)).on .starts
      | 4 => Sql.isNull.on .ends
      | _ => (Sql.atMost (Some (small 8))).on .ends)
  | Succ depth =>
    match Random.drawBelow 5 with
      | 0 => (shiftCondition depth).not
      | 1 | 2 => (shiftCondition depth).and (shiftCondition depth)
      | 3 => (shiftCondition depth).or (shiftCondition depth)
      | _ => shiftCondition depth

def genShiftChange (): {State Nat} Sql.Change Shift := match Random.drawBelow 6 with
  | 0 => Sql.to .hall (small 3)
  | 1 | 2 | 3 => Sql.to .starts (small 6)
  | _ => Sql.to .ends (perhaps (() => small 8))

def genPlaceChange (): {State Nat} Sql.Change Place := match Random.drawBelow 11 with
  | 0 => Sql.to .id (small 9)
  | 1 | 2 => Sql.to .hall (small 3)
  | 3 | 4 => Sql.to .row (perhaps (() => small 2))
  | 5 | 6 => Sql.to .seat (small 3)
  | 7 | 8 => Sql.to .ticket (perhaps (() => small 4))
  | _ => Sql.to .code (perhaps (() => small 9))

def genBoothChange (): {State Nat} Sql.Change Booth := match Random.drawBelow 4 with
  | 0 => Sql.to .hall (small 3)
  | 1 => Sql.to .number (small 3)
  | 2 => Sql.to .size (small 3)
  | _ => Sql.to .code (perhaps (() => small 4))

--| One to three of them.
def several (draw: () → {State Nat} a): {State Nat} List a := (1 ..= small 3).map (_ => draw ())

--| Writes of whole rows, and `set`s of one to three changes, which may
--| change one column twice. Those of places are most, since their table has
--| the most constraints for a `set` to meet.
def houseWriteKinds: List (Kind (Text, Sql.Write House)) :=
  let depth := () => Random.drawBelow 3
  let setPlaces: Kind (Text, Sql.Write House) := {
    kind = "house, set places",
    draw = name =>
      let changes := several genPlaceChange
      (name, Places.table.setThat changes (placeCondition (depth ())))
  }
  let setBooths: Kind (Text, Sql.Write House) := {
    kind = "house, set booths",
    draw = name =>
      let changes := several genBoothChange
      (name, Booths.table.setThat changes (boothCondition (depth ())))
  }
  [
    setPlaces,
    { kind = "house, insert a place", draw = name => (name, Places.table.insert (genPlace (small 9))) },
    setBooths,
    { kind = "house, change a place", draw = name => (name, Places.table.change (genPlace (small 9))) },
    { kind = "house, put in a place", draw = name => (name, Places.table.insertOrChange (genPlace (small 9))) },
    setPlaces,
    { kind = "house, insert a booth", draw = name => (name, Booths.table.insert (genBooth ())) },
    { kind = "house, change a booth", draw = name => (name, Booths.table.change (genBooth ())) },
    { kind = "house, put in a booth", draw = name => (name, Booths.table.insertOrChange (genBooth ())) },
    { kind = "house, put in a shift", draw = name => (name, Shifts.table.insertOrChange (genShift (small 9))) },
    setBooths,
    setPlaces,
    { kind = "house, insert a shift", draw = name => (name, Shifts.table.insert (genShift (small 9))) },
    { kind = "house, change a shift", draw = name => (name, Shifts.table.change (genShift (small 9))) },
    {
      kind = "house, change a shift that must be there",
      draw = name => (name, Shifts.table.changeExisting (genShift (small 9)))
    },
    setPlaces,
    {
      kind = "house, set shifts",
      draw = name =>
        let changes := several genShiftChange
        (name, Shifts.table.setThat changes (shiftCondition (depth ())))
    },
    {
      kind = "house, set shifts, one at least",
      draw = name =>
        let change := genShiftChange ()
        (name, Shifts.table.setExistingThat [change] (shiftCondition (depth ())))
    }
  ]

-- Running

--| The cases whose difference is known, by the start of their names:
--| printed and counted apart, and not a failure. One that agrees after all
--| is a failure, so the list is kept true.
--|
--| When a write after an add is refused before sending, the library says so
--| as soon as the number is known, and sends none of the writes after the
--| insert. The model goes through them in order, and answers the clash of
--| an earlier one (SW-8540).
def known: List Text := ["an add, then a tag that is taken, then one that can't be held"]

def isKnown (name: Text): Bool := known.any (start => name.startsWith start)

type Run = {
  connection: Postgres.Connection,
  compared: Nat,
  differences: Nat,
  knownSeen: Nat,
  refused: Nat := 0, -- the writes the server's answers refused with the model's clash
  fates: List Fate := []
}

--| Counts one generated operation: `change` is what became of it.
def Run.count (run: Run) (kind: Option Text) (writes: Bool) (change: Fate → Fate): Run := match kind with
  | None => run
  | Some kind =>
    let counted := (fate: Fate) => change { fate | made = fate.made + 1 }
    if run.fates.any (.kind == kind) then
      { run | fates = run.fates.map (fate => if fate.kind == kind then counted fate else fate) }
    else { run | fates = run.fates ++ [counted { kind, writes }] }

--| Counts a generated write that ended so: `sent` if it wasn't refused
--| before anything was sent, `told` if it changed the model.
def Run.countWrite (run: Run) (kind: Option Text) (sent changed: Bool) (ended: Postgres.Ended Sql.Clash a): Run :=
  let one := (yes: Bool) => if yes then 1 else 0
  run.count kind True (fate =>
    let reached := { fate | sent = fate.sent + one sent }
    match ended with
      | Saved _ => { reached | saved = fate.saved + 1, told = fate.told + one changed }
      | Declined clash =>
        { reached | refusals = countUp fate.refusals (reason clash ++ (if sent then "" else " (not sent)")) }
      | _ => { reached | refusals = countUp fate.refusals "failed" })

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
    | Err (StatementRefused error) if Some error.code == one.orError => None
    | Err failure => Some (one.expected, failure.describe)
  let agreed := difference.isNone
  let counted := run.count one.kind False (fate =>
    { fate |
      sent = fate.sent + (if answer.isOk then 1 else 0),
      told = fate.told + (if agreed ∧ one.tells then 1 else 0)
    })
  { counted | connection = after }.settle one.name [one.statement] difference

def Run.readAll (run: Run) (list: List Case): {Net, Clock, IO} Run := list.foldLeft run (soFar one => soFar.read one)

--| A write's steps, in order, inside a transaction: a step refused by
--| the rows it returns throws its clash, which takes the earlier steps
--| back, as `Sql.Write` requires of whoever runs it. A `judged` step's rows
--| go to the next of `judges`.
def performSteps (judges: List Sql.Judge): (steps: List Sql.Step) → {Postgres.Asking, Throw Sql.Clash} ()
  | [] => ()
  | [step, ..rest] =>
    let answer := Postgres.Asking.ask (send step.statement)
    match step.clash answer with
      | Some clash => Throw.throw clash
      | None =>
        if !step.judged then performSteps judges rest
        else
          match judges with
            | [] => Throw.throw (Sql.Clash.NotMade "nothing to judge the rows with")
            | [judge, ..later] =>
              match judge.verdict answer with
                | Ok None => performSteps later rest
                | Ok (Some clash) => Throw.throw clash
                | Err why => Throw.throw (Sql.Clash.NotMade why.describe)

--| Empties a model's tables and stores its rows with the library's own
--| inserts.
def Run.store (run: Run) (truncate: Text) (inserts: List Sql.Step) (shown: Text): {Net, Clock, IO} Run :=
  let (answer, after) := run.connection.run [Postgres.Query.plain truncate, ..inserts.map (step => send step.statement)]
  -- Each step is judged as its write says: an insert gives a row back, and what it asks first
  -- (is the key taken, is the row pointed at there) gives the rows of no refusal.
  let stored := match answer with
    | Ok answers =>
      answers.length == inserts.length + 1
        ∧ !((inserts.zip (answers.drop 1)).any (pair => (pair.fst.clash pair.snd).isSome))
    | Err _ => False
  if stored then { run | connection = after }
  else
    IO.print "DIFFERENCE: the model could not be stored: ${shown}"
    { run | connection = after, differences = run.differences + 1 }

--| Stores the model. The parcels go in last first: stored by number, the
--| first PostgreSQL meets of the rows an order leaves level would be the one
--| the model answers, by luck, and the comparison would miss an order that
--| doesn't settle them.
def Run.fill (run: Run) (state: Depot): {Net, Clock, IO} Run :=
  run.store "truncate events, parcels, couriers"
    (state.couriers.flatMap (row => (Couriers.table.insert row).steps)
      ++ state.parcels.reverse.flatMap (row => (Parcels.table.insert row).steps)
      ++ state.events.flatMap (row => (Events.table.insert row).steps))
    "${state}"

def Run.fillDiary (run: Run) (state: Diary): {Net, Clock, IO} Run :=
  run.store "truncate visits" (state.visits.flatMap (row => (Visits.table.insert row).steps)) "${state}"

def Run.holdsDiary (run: Run) (name: Text) (state: Diary): {Net, Clock, IO} Run :=
  run.readAll [ofQuery "visits after ${name}" state visits]

--| The three tables, each compared with the model's.
def Run.holds (run: Run) (name: Text) (state: Depot): {Net, Clock, IO} Run := run.readAll [
  ofQuery "couriers after ${name}" state couriers,
  ofQuery "parcels after ${name}" state parcels,
  ofQuery "events after ${name}" state events
]

--| Whether an error's code is the kind of refusal the model gave.
def fits (clash: Sql.Clash) (code: Text): Bool := match clash with
  -- A constraint's error is not the model's refusal: `Sql.overPostgres` would fail the request
  -- where the model answers a clash (SW-8044). The library asks for these, so an error is a difference.
  | Taken _ => False
  | Missing _ _ _ => False
  | StillUsed _ _ _ => False
  | CantHold _ _ _ => code.startsWith "22"
  | Sql.Clash.IsMade _ _ => False
  | Sql.Clash.NotMade _ => False
  | Sql.Clash.NoSuchRow _ => False
  | Sql.Clash.CheckFails _ _ => False

--| Sends a write as one transaction, or nothing when the write says it is
--| refused before sending, and compares how it ended, and the tables
--| afterwards, with the model (`holds`); then puts the tables back
--| (`fill`).
def Run.writeOn [auto eq: DecEq db] (run: Run) (kind: Option Text) (fill: Run → db → {Net, Clock, IO} Run)
    (holds: Run → Text → db → {Net, Clock, IO} Run) (state: db) (name: Text) (write: Sql.Write db):
    {Net, Clock, IO} Run :=
  let (ended, after) := match write.refused with
    | Some clash => (Declined clash, run.connection)
    | None => run.connection.transaction (tries := 3) (() => performSteps write.judges write.steps)
  let model := write.apply state
  let modelSays := match model with
    | Ok _ => "saved"
    | Err clash => "refused: ${clash}"
  let (agrees, serverSays) := match ended, model with
    | Saved _, Ok _ => (True, "saved")
    | Saved _, Err _ => (False, "saved")
    | Declined clash, Err expected => (clash == expected, "refused: ${clash}")
    | Declined clash, Ok _ => (False, "refused: ${clash}")
    | NotSaved (StatementRefused error), Err expected => (fits expected error.code, error.describe)
    | NotSaved why, _ => (False, why.describe)
    | NobodyKnows why, _ => (False, "nobody knows: ${why.describe}")
  let sent := write.steps.map .statement
  let counted := run.countWrite kind (write.refused.isNone ∧ !sent.isEmpty) (write.leaves state != state) ended
  let settled :=
    { counted | connection = after }.settle
      "${name}: how it ended"
      sent
      (if agrees then None else Some (modelSays, serverSays))
  let outcome := match ended with
    | Declined _ if write.refused.isNone ∧ agrees => { settled | refused = settled.refused + 1 }
    | _ => settled
  -- After a write known to differ the tables are whatever the difference left: put back, not compared.
  if isKnown name then fill outcome state
  else
    let checked := holds outcome name (write.leaves state)
    match ended with
      | Saved _ => fill checked state
      | _ => checked

def Run.writeAll (run: Run) (state: Depot) (writes: List (Text, Sql.Write Depot)): {Net, Clock, IO} Run :=
  writes.foldLeft run (soFar (name, write) => soFar.writeOn None Run.fill Run.holds state name write)

--| One generated diary, as [`Run.round`] does for a depot.
def Run.diary (run: Run) (round seed count: Nat): {Net, Clock, IO} Run :=
  let (diary, queries, writes) := Random.eval seed (() =>
    let made := until (diary => round != 0 ∨ 5 ≤ diary.visits.length) genDiary 100
    (
      made,
      ofEach (visitQueryKinds made) round count .tells (number => "generated ${number}") |> .map ofKind,
      ofEach (visitWriteKinds made) round count (changes made) (number => "generated write ${number}")
    ))
  let before := run.differences
  let read := run.fillDiary diary |> .holdsDiary "storing the diary" diary |> .readAll queries
  let done := writes.foldLeft read (soFar (kind, name, write) =>
    soFar.writeOn (Some kind) Run.fillDiary Run.holdsDiary diary name write)
  if done.differences == before then done
  else
    IO.print "  the diary of seed ${seed}: ${diary}"
    done

def Run.fillHouse (run: Run) (state: House): {Net, Clock, IO} Run :=
  run.store "truncate places, booths, shifts"
    (state.places.flatMap (row => (Places.table.insert row).steps)
      ++ state.booths.flatMap (row => (Booths.table.insert row).steps)
      ++ state.shifts.flatMap (row => (Shifts.table.insert row).steps))
    "${state}"

def Run.holdsHouse (run: Run) (name: Text) (state: House): {Net, Clock, IO} Run := run.readAll [
  ofQuery "places after ${name}" state Places.table.all,
  ofQuery "booths after ${name}" state Booths.table.all,
  ofQuery "shifts after ${name}" state Shifts.table.all
]

def Run.fillGuests (run: Run) (state: Guests): {Net, Clock, IO} Run :=
  run.store "truncate names, calls"
    (state.names.flatMap (row => (Names.table.insert row).steps)
      ++ state.calls.flatMap (row => (Calls.table.insert row).steps))
    "${state}"

--| Generated names, with `count` searches of them.
def Run.guests (run: Run) (round seed count: Nat): {Net, Clock, IO} Run :=
  let (guests, queries) := Random.eval seed (() =>
    let made := genGuests ()
    (made, ofEach (searchKinds made) round count .tells (number => "generated ${number}") |> .map ofKind))
  let done := run.fillGuests guests |> .readAll queries
  if done.differences == run.differences then done
  else
    IO.print "  the names of seed ${seed}: ${guests}"
    done

--| Generated houses, `count` of them, with ten writes each.
def Run.houses (run: Run) (seed count: Nat): {Net, Clock, IO} Run := (0 ..< count).foldLeft run (soFar number =>
  let (house, writes) := Random.eval (seed * 100000 + number) (() =>
    let made := genHouse ()
    (
      made,
      inTurn houseWriteKinds { from = number * 10 } 10 (changes made) (write =>
        "generated write ${write} of house ${number}")
    ))
  let done := writes.foldLeft (soFar.fillHouse house) (within (kind, name, write) =>
    within.writeOn (Some kind) Run.fillHouse Run.holdsHouse house name write)
  if done.differences == soFar.differences then done
  else
    IO.print "  house ${number} of seed ${seed}: ${house}"
    done)

--| Rows another program stored that the library can't read, one at a time;
--| then a session in another time zone, where moments are not read, while
--| those that are sent still mean the same.
def Run.strangers (run: Run): {Net, Clock, IO} Run :=
  let refused := strangers.foldLeft run (soFar (began, day, column) =>
    soFar.plainly ["truncate visits", "insert into visits (id, began, day) values (1, '${began}', '${day}')"]
      |> .read (Case.unread "strangers: ${began}, ${day}" column))
  let count := (moment: Instant) =>
    ofOne
      "strangers: counted in another time zone, at least ${moment}"
      telltale
      (visits.where (.began) (Sql.atLeast moment) |> .total Sql.count)
  -- The day, the month and the year are UTC's also where the session's are not.
  let days := [
    ofOrdered "strangers: by day in another time zone" telltale
      (visits.groupBy (Sql.dayOf (.began)) Sql.count |> .ordered Sql.byKey.ascending),
    for day in telltaleDays => ofOne
      "strangers: began on ${day}, in another time zone"
      telltale
      (visits.whereThat ((Sql.dayOf (.began)).passes (Sql.is day)) |> .total Sql.count),
    ..calendarInParis
  ]
  let elsewhere :=
    refused.fillDiary telltale
      |> .plainly ["set timezone = 'Europe/Paris'"]
      |> .read (Case.unread "strangers: a session in Paris" "visits.began")
      |> .readAll (telltaleMoments.map count ++ days)
      |> .plainly ["set timezone = 'UTC'", "set datestyle = 'SQL, DMY'"]
      |> .read (Case.unread "strangers: a session with another date style" "visits.began")
  elsewhere.plainly ["set datestyle = 'ISO'", "alter table visits alter column began type timestamp"]
    |> .read (Case.unread "strangers: a timestamp without a zone" "visits.began")
    |> .plainly visitTables

def Run.plainly (run: Run) (texts: List Text): {Net, Clock, IO} Run :=
  let (answer, after) := run.connection.run (texts.map Postgres.Query.plain)
  match answer with
    | Ok _ => { run | connection = after }
    | Err failure =>
      IO.print "DIFFERENCE: the tables could not be made: ${failure.describe}"
      { run | connection = after, differences = run.differences + 1 }

def Run.writeSteps (run: Run) (steps: List Sql.Step): {Net, Clock, IO} Run :=
  let (answer, after) := run.connection.run (steps.map (step => send step.statement))
  match answer with
    | Ok _ => { run | connection = after }
    | Err failure =>
      IO.print "DIFFERENCE: rows could not be stored: ${failure.describe}"
      { run | connection = after, differences = run.differences + 1 }

--| An add's steps inside a transaction: what comes before the insert, the
--| insert, whose row back is the new number, then what uses the number. The
--| number, or `None` when no number could be read.
def performAdd (add: Sql.Add Ledger): {Postgres.Asking, Throw Sql.Clash} Option Nat := match add.steps.reverse with
  | [] => None
  | [step, ..earlier] =>
    performSteps add.judges (add.before ++ earlier.reverse)
    let answer := Postgres.Asking.ask (send step.statement)
    match step.noRow with
      | Some clash if answer.rows.isEmpty => Throw.throw clash
      | _ =>
        match readRows add.read answer with
          | Ok [key] =>
            match add.unfit key with
              | Some clash => Throw.throw clash
              | None =>
                performSteps (add.restJudges key) (add.rest key)
                Some key
          | _ => None

def Run.ledger (run: Run) (name: Text) (state: Ledger): {Net, Clock, IO} Run :=
  run.readAll [ofQuery "notes after ${name}" state Notes.table.all, ofQuery "tags after ${name}" state Tags.table.all]

--| Sends an add as one transaction and compares what came back with what
--| `Sql.Add.Allows` allows: saved with a number no row had and the
--| tables the model has with that number, or refused for a cause the
--| model has with some number no row had. A refusal doesn't say which
--| number the database made, so the numbers tried are the small ones, the
--| tags' own, which may be in the way of any number, and the model's own,
--| `above`. Answers the model to go on from.
def Run.add (run: Run) (state: Ledger) (kind: Option Text) (name: Text) (add: Sql.Add Ledger):
    {Net, Clock, IO} (Run, Ledger) :=
  let (ended, after) := match add.refused with
    | Some clash => (Declined clash, run.connection)
    | None => run.connection.transaction (tries := 3) (() => performAdd add)
  let refusals :=
    ((1 ..= 60) ++ state.tags.map .note ++ [add.above state]).filter (add.fresh state)
      |> .filterMap (key =>
        match add.apply key state with
          | Err clash => Some clash
          | Ok _ => None)
  let modelSays := match refusals with
    | [] => "saved, with a number no row has"
    | [clash, .._] => "saved with a number no row has, or with some numbers refused: ${clash}"
  let (next, serverSays) := match ended with
    | Saved (Some key) =>
      (match add.apply key state with
        | Ok left if add.fresh state key => (Some left, "saved")
        | Ok _ => (None, "saved, with the number ${key}, which a row had")
        | Err clash => (None, "saved, with the number ${key}; the model with it: refused: ${clash}"))
    | Saved None => (None, "saved, and no number could be read")
    | Declined clash => (if clash ∈ refusals then Some state else None, "refused: ${clash}")
    | NotSaved (StatementRefused error) =>
      (if refusals.any (expected => fits expected error.code) then Some state else None, error.describe)
    | NotSaved why => (None, why.describe)
    | NobodyKnows why => (None, "nobody knows: ${why.describe}")
  let sent := (add.before ++ add.steps).map .statement ++ (add.rest (add.above state)).map .statement
  let now := next.getOr state
  let outcome :=
    { (run.countWrite kind add.refused.isNone (now != state) ended) | connection = after }.settle
      "${name}: how it ended"
      sent
      (if next.isSome then None else Some (modelSays, serverSays))
  (outcome.ledger name now, now)

--| A run of generated adds, each on the tables the last one left, so the
--| numbers have the gaps that refused adds leave.
def Run.adds (run: Run) (seed count: Nat): {Net, Clock, IO} Run :=
  let start: Ledger := { notes = [], tags = tagsInTheWay }
  let ready :=
    run.plainly ["truncate notes, tags restart identity"]
      |> .writeSteps (tagsInTheWay.flatMap (tag => (Tags.table.insert tag).steps))
      |> .ledger "storing the tags" start
  let first := fixedAdds.foldLeft (ready, start) ((soFar, state) (name, add) => soFar.add state None name add)
  let (done, _) := (0 ..< count).foldLeft first ((soFar, state) number =>
    let drawn := Random.eval (seed * 100000 + number) (() =>
      inTurn addKinds { from = number } 1 (addSaves state) (turn => "add ${turn}"))
    match drawn with
      | [(kind, name, add), .._] => soFar.add state (Some kind) name add
      | [] => (soFar, state))
  done

--| One generated model with `count` queries and as many writes.
def Run.round (run: Run) (round seed count: Nat): {Net, Clock, IO} Run :=
  let (depot, queries, writes) := Random.eval seed (() =>
    let made := until (depot => round != 0 ∨ depot.isFull) genDepot 1000
    (
      made,
      ofEach (queryKinds made) round count .tells (number => "generated ${number}") |> .map ofKind,
      ofEach (writeKinds made) round count (changes made) (number => "generated write ${number}")
    ))
  let before := run.differences
  let done := run.fill depot |> .holds "storing the model" depot |> .readAll queries |> .readAll (edges depot)
  let written :=
    writes.foldLeft done (soFar (kind, name, write) => soFar.writeOn (Some kind) Run.fill Run.holds depot name write)
  if written.differences == before then written
  else
    IO.print "  the model of seed ${seed}: ${depot}"
    written

-- A page at a time (SW-8553): the rows after a place in an order.

--| The rows after `last` in the order, as a case. An order of the library's
--| takes every cursor that it made itself, so a refusal is a difference. It
--| tells something when the place parts the list: some rows are after it, and
--| some aren't.
def ofAfter [auto eq: DecEq out] [auto show: Show out] (name: Text) (state: db)
    (sorted: Sql.Ordered db row out) (last: row):
    Case :=
  match sorted.after (sorted.cursor last) with
    | Some rest =>
      let found := ofOrdered name state rest
      { found | tells = found.tells ∧ (rest.rows state).length < (sorted.rows state).length }
    | None => {
      name,
      statement = sorted.statement,
      expected = "the rows after a place",
      judge = _ => Some ("the rows after a place", "the order refused its own cursor"),
      tells = True
    }

--| The order, with up to two more after it and as often as not the key, so
--| that the place is one row's or that of several, and as often as not a
--| limit.
def pageOf (sorted: Sql.Ordered db row out) (order: () → {State Nat} Sql.Order row) (key: Sql.Order row):
    {State Nat} Sql.Ordered db row out :=
  let second := if Random.drawChance 2 then sorted.thenBy (order ()) else sorted
  let third := if Random.drawChance 3 then second.thenBy (order ()) else second
  let keyed := if Random.drawChance 2 then third.thenBy key else third
  if Random.drawChance 2 then keyed.limit (Random.drawBelow 5) else keyed

--| A parcel to go on after: one that is there, or one that isn't, with
--| values that no column holds among them.
def lastParcel (depot: Depot): {State Nat} Parcel :=
  let made := genParcel depot (Random.drawChance 2)
  if Random.drawChance 4 then { made | owner = pick unheld "" }
  else if Random.drawChance 3 then made
  else pick depot.parcels made

--| Pages of parcels, of what joins them, of groups of them and of the first of
--| each owner's; and questions about the difference of two of a parcel's
--| numbers.
def parcelPageKinds (depot: Depot): List (Kind Case) :=
  let narrowed := (_: ()) => (if Random.drawChance 2 then parcels else parcels.whereThat (parcelCondition depot 1))
  let key := (_: ()) => (if Random.drawChance 2 then Sql.ascending .id else Sql.descending .id)
  let ordered := (_: ()) => pageOf ((narrowed ()).ordered (parcelOrder ())) parcelOrder (key ())
  [
    {
      kind = "page of a left join",
      draw = name =>
        let joined := (narrowed ()).leftJoin couriers Depot.carriedBy.toTarget
        let carrier := if Random.drawChance 2 then None else Some (newCourier (pick courierIds 7) "")
        let sorted :=
          if Random.drawChance 2 then joined.ordered (Sql.ifAny .id).ascending
          else joined.ordered (Sql.ifAny .id).descending
        ofAfter name depot (sorted.thenBy (Sql.ofLeft .id).ascending) { left = lastParcel depot, right = carrier }
    },
    {
      kind = "page of groups",
      draw = name =>
        let grouped := (narrowed ()).groupBy (Sql.the .courier) load
        let groups := bounded grouped
        match grouped.run depot with
          | [] => ofGroups name depot groups
          | [first, ..rest] =>
            let sorted := groups.ordered (loadOrder ()) |> .thenBy (loadOrder ()) |> .thenBy Sql.byKey.ascending
            ofAfter name depot sorted (pick [first, ..rest] first)
    },
    {
      kind = "page of the first of each",
      draw = name =>
        ofAfter name depot
          (pageOf ((firsts (narrowed ())).ordered (parcelOrder ())) parcelOrder (key ()))
          (lastParcel depot)
    },
    {
      kind = "page: whether there is more",
      draw = name =>
        let sorted := ordered ()
        let last := lastParcel depot
        match sorted.after (sorted.cursor last) with
          | None => ofAfter name depot sorted last
          | Some rest => ofOne name depot rest.any
    },
    {
      kind = "sorted by a difference",
      draw = name =>
        let less := parcelDifference ()
        let order := if Random.drawChance 2 then less.ascending else less.descending
        ofOrdered name depot (finished ((narrowed ()).ordered order))
    },
    {
      kind = "a bound on a difference",
      draw = name =>
        let bound := (pick weights 0).toInt - (pick someIds 0).toInt
        let check := if Random.drawChance 2 then Sql.atLeast bound else (Sql.lessThan bound).not
        ofQuery name depot ((narrowed ()).whereThat ((parcelDifference ()).passes check))
    },
    {
      kind = "page by a difference",
      draw = name =>
        let sorted := (narrowed ()).ordered (parcelDifference ()).descending
        ofAfter name depot (pageOf sorted parcelOrder (key ())) (pick depot.parcels (lastParcel depot))
    },
    { kind = "page of parcels", draw = name => ofAfter name depot (ordered ()) (lastParcel depot) }
  ]

--| Pages of visits, whose columns are days and moments, some of them null.
def visitPageKinds (diary: Diary): List (Kind Case) :=
  let paged := (name: Text) (first: () → {State Nat} Sql.Order Visit) =>
    let narrowed := if Random.drawChance 2 then visits else visits.whereThat (visitCondition diary 1)
    let key := if Random.drawChance 2 then Sql.ascending .id else Sql.descending .id
    let made := genVisit diary
    let last := if Random.drawChance 3 then made else pick diary.visits made
    ofAfter name diary (pageOf (narrowed.ordered (first ())) visitOrder key) last
  [
    { kind = "page of visits", draw = name => paged name visitOrder },
    {
      kind = "page of visits by day",
      draw = name =>
        paged name (() => if Random.drawChance 2 then (Sql.dayOf .began).descending else (Sql.dayOf .ended).ascending)
    }
  ]

-- The months and the years of days and of moments (SW-8556).

--| A month or a year of each kind of column, of the telltale days and of
--| days that no column holds.
def calendarCases: List Case := [
  ofOrdered "telltale: by the month of a day" telltale
    (visits.groupBy (Sql.monthOf .day) Sql.count |> .ordered Sql.byKey.ascending),
  ofOrdered "telltale: by the year of a day that may be null" telltale
    (visits.groupBy (Sql.yearOf .due) Sql.count |> .ordered Sql.byKey.descending),
  ofOrdered "telltale: by the month of a moment" telltale
    (visits.groupBy (Sql.monthOf .began) (Sql.the .began).least |> .ordered Sql.byKey.ascending),
  ofOrdered "telltale: by the year of a moment that may be null" telltale
    (visits.groupBy (Sql.yearOf .ended) (Sql.the .began).greatest |> .ordered Sql.byKey.ascending),
  ofOrdered "telltale: by the year and the month" telltale
    (visits.groupByAll (Sql.yearOf .began, Sql.monthOf .day) Sql.count
      |> .ordered Sql.byKey.first.ascending
      |> .thenBy Sql.byKey.second.descending),
  for day in telltaleDays ++ unheldDays => ofQuery
    "telltale: in the month of ${day}"
    telltale
    (visits.whereThat ((Sql.monthOf .day).passes (Sql.is day.firstOfMonth))),
  for day in telltaleDays ++ unheldDays => ofQuery
    "telltale: began in the year of ${day}"
    telltale
    (visits.whereThat ((Sql.yearOf .began).passes (Sql.is day.firstOfYear)))
]

--| Those that read back only days, for a session in another time zone.
def calendarInParis: List Case := [
  ofOrdered "strangers: by the month of a moment" telltale
    (visits.groupBy (Sql.monthOf .began) Sql.count |> .ordered Sql.byKey.ascending),
  ofOrdered "strangers: by the month of a day" telltale
    (visits.groupBy (Sql.monthOf .day) Sql.count |> .ordered Sql.byKey.ascending),
  ofOrdered "strangers: by the year of a moment that may be null" telltale
    (visits.groupBy (Sql.yearOf .ended) Sql.count |> .ordered Sql.byKey.ascending)
]

--| Questions about the months or the years of a generated diary.
def calendarKinds (diary: Diary): List (Kind Case) :=
  let narrowed := (_: ()) => visits.whereThat (visitCondition diary 1)
  [
    {
      kind = "calendar by month",
      draw = name =>
        ofOrdered name diary ((narrowed ()).groupBy (Sql.monthOf .day) Sql.count |> .ordered Sql.byKey.ascending)
    },
    {
      kind = "calendar by the year it was due",
      draw = name =>
        ofOrdered name diary ((narrowed ()).groupBy (Sql.yearOf .due) Sql.count |> .ordered Sql.byKey.descending)
    },
    {
      kind = "calendar by the month it ended",
      draw = name =>
        ofOrdered name diary
          ((narrowed ()).groupBy (Sql.monthOf .ended) (Sql.dayOf .began).least |> .ordered Sql.byKey.ascending)
    },
    {
      kind = "calendar by the year it began",
      draw = name =>
        ofOrdered name diary
          ((narrowed ()).groupBy (Sql.yearOf .began) (Sql.monthOf .began).greatest |> .ordered Sql.byKey.ascending)
    },
    {
      kind = "calendar: the months and the years",
      draw = name =>
        ofRows name diary
          ((narrowed ()).select
            (Sql.Choice.of ((began: Date) (ended: Option Date) (day: Date) => (began, ended, day))
              |> .with (Sql.monthOf .began)
              |> .with (Sql.yearOf .ended)
              |> .with (Sql.monthOf .day)))
    },
    {
      kind = "calendar since a month",
      draw = name =>
        let asked := askedDay diary
        ofQuery name diary ((narrowed ()).whereThat ((Sql.monthOf .began).passes (Sql.atLeast asked)))
    },
    {
      kind = "calendar in a year",
      draw = name =>
        let asked := askedDay diary
        ofQuery name diary ((narrowed ()).whereThat ((Sql.yearOf .due).passes (Sql.is (Some asked.firstOfYear))))
    },
    {
      kind = "calendar: a page by month",
      draw = name =>
        let made := genVisit diary
        let sorted := (narrowed ()).ordered (Sql.monthOf .ended).descending |> .thenBy (Sql.yearOf .day).ascending
        ofAfter name diary (sorted.thenBy (Sql.ascending .id)) (pick diary.visits made)
    }
  ]

--| `count` pages of a generated depot, and as many of a generated diary and
--| questions about its months and years.
def Run.pages (run: Run) (round seed count: Nat): {Net, Clock, IO} Run :=
  let (depot, ofParcels, diary, ofVisits) := Random.eval seed (() =>
    let depot := until (depot => round != 0 ∨ depot.isFull) genDepot 1000
    let diary := until (diary => round != 0 ∨ 5 ≤ diary.visits.length) genDiary 100
    (
      depot,
      ofEach (parcelPageKinds depot) round count .tells (number => "generated page ${number}") |> .map ofKind,
      diary,
      (ofEach (visitPageKinds diary) round count .tells (number => "generated page ${number}")
            ++ ofEach (calendarKinds diary) round count .tells (number => "generated ${number}")).map ofKind
    ))
  let done := run.fill depot |> .readAll ofParcels |> .fillDiary diary |> .readAll ofVisits
  if done.differences != run.differences then IO.print "  the pages of seed ${seed}: ${depot}, ${diary}"
  done

--| A line for each kind there is, before any is made, so that one that never
--| is made is seen.
def allKinds: List Fate :=
  let kinds := [
    for one in addKinds => (one.kind, True),
    for one in searchKinds Blank.blank => (one.kind, False),
    for one in houseWriteKinds => (one.kind, True),
    for one in queryKinds Blank.blank => (one.kind, False),
    for one in writeKinds Blank.blank => (one.kind, True),
    for one in visitQueryKinds Blank.blank => (one.kind, False),
    for one in visitWriteKinds Blank.blank => (one.kind, True),
    for one in parcelPageKinds Blank.blank => (one.kind, False),
    for one in visitPageKinds Blank.blank => (one.kind, False),
    for one in calendarKinds Blank.blank => (one.kind, False)
  ]
  kinds.unique.map ((kind, writes) => { kind, writes })

def compare (connection: Postgres.Connection) (seed count: Nat): {Net, Clock, IO} Run :=
  let start: Run := { connection, compared = 0, differences = 0, knownSeen = 0, fates = allKinds }
  let fixed :=
    start.plainly pairsTables
      |> .readAll fixedPairs
      |> .readAll longNames
      |> .plainly tables
      |> .fill big
      |> .holds "storing the fixed model" big
      |> .readAll (fixedOn big)
      |> .readAll (edges big)
      |> .writeAll big fixedWrites
      |> .fill heavy
      |> .readAll heavyCases
      |> .plainly amountTables
      |> .writeSteps (amounts.flatMap (row => (Amounts.table.insert row).steps))
      |> .readAll amountCases
      |> .readAll talliedCases
      |> .fill words
      |> .readAll wordCases
      |> .plainly madeTables
      |> .adds seed count
      |> .plainly visitTables
      |> .strangers
      |> .fillDiary telltale
      |> .readAll telltaleCases
      |> .readAll calendarCases
      |> .plainly nameTables
      |> .fillGuests folding
      |> .readAll [many, ..foldingCases]
      |> .fillGuests eachSyllable
      |> .readAll syllableCases
      |> .guests 0 seed count
      |> .guests 1 (seed + 1000) count
      |> .guests 2 (seed + 2000) count
      |> .plainly houseTables
      |> .houses seed count
  let generated := (0 ..< 3).foldLeft fixed (soFar round =>
    soFar.round round (seed + round) count |> .diary round (seed + round) count)
  (0 ..< 3).foldLeft generated (soFar round => soFar.pages round (seed + round) count)

def main (): {IO} ExitStatus := Net.real (() =>
  Entropy.system (() =>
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
                "${database}, seed ${seed}: ${run.compared} comparisons, ${run.differences} differences, ${run.knownSeen} known differences, ${run.refused} writes refused by an answer"
              IO.print heading
              run.fates.forEach (IO.print ∘ .line)
              let starved := run.fates.filter (.starved.isSome)
              if !starved.isEmpty then
                IO.print
                  "${starved.length} kinds of generated operation tested nothing, or not what they are for: see the arrows. A larger COUNT makes more of each."
              if run.differences == 0 ∧ starved.isEmpty ∧ run.connection.isOpen then ExitStatus.success
              else ExitStatus.failure)
        | _ =>
          IO.print "usage: stitchwort run agreement.sw -- PORT DATABASE SEED COUNT"
          ExitStatus.of 2)))
