-- A parcel service on `Std.Sql` (docs/proposals/sql-library.md): tables as
-- values, queries and writes that hold both the SQL they would send and
-- what they mean on a model, a schema the descriptions are checked
-- against, and three things the author is sure of: an owner is shown only
-- their own parcels, no two parcels share a code, and every delivered
-- parcel has its event. No database is involved: `Depot` is the model.

import Std (Bool, DecEq, Eq, Exists, Int, List, Nat, Option, Result, Sql, Text, byDecision)
import Std.Sql.Clash (Taken, Missing, StillUsed, CantHold)
import Std.Sql.Kind (TextKind, IntegerKind, BooleanKind)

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

-- The database's tables, as data. Here by hand; a tool may write it from
-- the migrations later.
def Schema.current: Sql.Schema := {
  tables = [
    {
      name = "couriers",
      columns = [
        { name = "id", kind = IntegerKind, nullable = False },
        { name = "name", kind = TextKind, nullable = False }
      ],
      key = ["id"],
      unique = [],
      references = []
    },
    {
      name = "parcels",
      columns = [
        { name = "id", kind = IntegerKind, nullable = False },
        { name = "tracking", kind = TextKind, nullable = False },
        { name = "owner", kind = TextKind, nullable = False },
        { name = "grams", kind = IntegerKind, nullable = False },
        { name = "courier", kind = IntegerKind, nullable = True },
        { name = "delivered", kind = BooleanKind, nullable = False }
      ],
      key = ["id"],
      unique = [["tracking"]],
      references = [{ column = "courier", target = "couriers", key = "id" }]
    },
    {
      name = "events",
      columns = [
        { name = "id", kind = IntegerKind, nullable = False },
        { name = "parcel", kind = IntegerKind, nullable = False },
        { name = "kind", kind = TextKind, nullable = False }
      ],
      key = ["id"],
      unique = [],
      references = [{ column = "parcel", target = "parcels", key = "id" }]
    }
  ]
}

-- A description that falls behind the schema stops the build, and the
-- message is the list that should have been empty.
theorem couriersFit: Couriers.table.faults Schema.current = [] := byDecision
theorem parcelsFit: Parcels.table.faults Schema.current = [] := byDecision
theorem eventsFit: Events.table.faults Schema.current = [] := byDecision

def parcelById (id: Nat): Sql.Query Depot Parcel := Parcels.table.all |> .where (Parcels.id.is id)

def parcelsOf (owner: Text) (atLeast: Nat): Sql.Ordered Depot Parcel :=
  Parcels.table.all
    |> .where (Parcels.owner.is owner)
    |> .where (Parcels.grams.atLeast atLeast)
    |> .orderBy Parcels.grams
    |> .thenBy Parcels.id

def book (parcel: Parcel): Sql.Write Depot := Parcels.table.insert parcel

def deliver (id event: Nat): Sql.Write Depot :=
  Parcels.table.set [Parcels.delivered.to True] (Parcels.id.is id)
    |> .then (Events.table.insert { id = event, parcel = id, kind = "delivered" })

def depot: Depot := {
  parcels = [
    { id = 1, tracking = "SW1", owner = "ada", grams = 1200, courier = Some 7, delivered = False },
    { id = 2, tracking = "SW2", owner = "ada", grams = 20, courier = None, delivered = False },
    { id = 3, tracking = "SW3", owner = "bob", grams = 500, courier = Some 7, delivered = False }
  ],
  couriers = [{ id = 7, name = "Swift" }, { id = 8, name = "Hare" }],
  events = []
}

def parcel4 (tracking: Text) (courier: Option Nat): Parcel :=
  { id = 4, tracking, owner = "cy", grams = 5, courier, delivered = False }

test "a parcel by id" := ((parcelById 3).run depot).map .tracking == ["SW3"]

test "an owner's parcels over a weight, lightest first" :=
  ((parcelsOf "ada" 10).run depot).map .tracking == ["SW2", "SW1"]

test "only the first" := ((parcelsOf "ada" 10 |> .limit 1).run depot).map .tracking == ["SW2"]

test "what is sent: names quoted, values apart" :=
  (parcelsOf "ada" 10 |> .limit 1).statement
    == {
      text = "select \"id\", \"tracking\", \"owner\", \"grams\", \"courier\", \"delivered\" from \"parcels\" where (\"owner\" = $1) and (\"grams\" >= $2) order by \"grams\", \"id\" limit $3",
      values = [Sql.Value.Words "ada", Sql.Value.Whole 10, Sql.Value.Whole 1]
    }

test "a tracking code already taken is a value" :=
  ((book (parcel4 "SW1" None)).apply depot).map (.parcels.length) == Err (Taken "parcels")

test "which parcel is in the way: a read, in the same transaction" :=
  ((Parcels.table.clashing (parcel4 "SW1" None)).run depot).map .id == [1]

test "a courier that isn't there" :=
  ((book (parcel4 "SW4" (Some 9))).apply depot).map (.parcels.length) == Err (Missing "parcels" "courier" "couriers")

test "delivered, with its event" :=
  ((deliver (id := 2) (event := 1)).apply depot).map (d => (d.parcels.filter .delivered |> .map .id, d.events.length))
    == Ok ([2], 1)

test "both or neither: no such parcel, so no event and nothing saved" :=
  (deliver (id := 9) (event := 1)).leaves depot == depot

test "a courier with parcels can't be deleted" :=
  ((Couriers.table.delete (Couriers.id.is 7)).apply depot).map (.couriers.length)
    == Err (StillUsed "couriers" "parcels" "courier")

test "a courier with none can" :=
  ((Couriers.table.delete (Couriers.id.is 8)).apply depot).map (.couriers.map .id) == Ok [7]

test "a null passes neither a condition nor its opposite" :=
  let with7 := Parcels.courier.is (Some 7)
  ((Parcels.table.all |> .where with7).run depot).length + ((Parcels.table.all |> .where with7.not).run depot).length
    == 2

test "what an insert sends" :=
  (book (parcel4 "SW4" None)).steps.map .statement.text
    == ["insert into \"parcels\" (\"id\", \"tracking\", \"owner\", \"grams\", \"courier\", \"delivered\") values ($1, $2, $3, $4, $5, $6) on conflict do nothing returning \"id\""]

-- What a database sends for a query: each column's name and type number,
-- and each row's values as text, or null.
def heading: List (Text, Nat) :=
  [("id", 20), ("tracking", 25), ("owner", 25), ("grams", 20), ("courier", 20), ("delivered", 16)]

test "a row from the database becomes a parcel" :=
  (parcelById 3).answer heading [[Some "3", Some "SW3", Some "bob", Some "500", None, Some "f"]]
    == Ok [{ id = 3, tracking = "SW3", owner = "bob", grams = 500, courier = None, delivered = False }]

test "a row that doesn't fit says where and what, never the value" :=
  ((parcelById 3).answer heading [[Some "3", Some "SW3", None, Some "500", None, Some "f"]]).mapError .words
    == Err "parcels.owner: a null, and the type here is not an Option"
    ∧ ((parcelById 3).answer heading [[Some "3", Some "SW3", Some "bob", Some "-500", None, Some "f"]]).mapError .words
      == Err "parcels.grams: a negative number, and the type here is Nat"

test "a tracking code a database can't hold is refused, and nothing is sent" :=
  (book (parcel4 "SW\u{0}4" None)).apply depot == Err (CantHold "parcels" "tracking")
    ∧ (book (parcel4 "SW\u{0}4" None)).steps == []

-- Changing a whole parcel can break the tracking code's uniqueness, and
-- the database's error for that ends the transaction; so the read that
-- finds a clash is sent first.
test "a change asks who is in its way before it updates" :=
  let moved := parcel4 "SW1" None |> (parcel => { parcel | id = 2 })
  ((Parcels.table.change moved).steps.map .atRows) == [Some (1, Taken "parcels"), None]
    ∧ ((Parcels.table.blocking moved).run depot).map .id == [1]
    ∧ (Parcels.table.change moved).apply depot == Err (Taken "parcels")

-- A description gone stale: the tracking column misspelt and no longer
-- unique, and the events' reference forgotten.
def Parcels.stale: Sql.Table Depot Parcel := { Parcels.table |
  shape = Sql.Shape.of ((id: Nat) (tracking owner: Text) (grams: Nat) (courier: Option Nat) (delivered: Bool) =>
    { id, tracking, owner, grams, courier, delivered })
    |> .with Parcels.id
    |> .with { Parcels.tracking | name = "traking" }
    |> .with Parcels.owner
    |> .with Parcels.grams
    |> .with Parcels.courier
    |> .with Parcels.delivered,
  whole = parcel => byComputing,
  unique = [],
  referredBy = []
}

test "a stale description's faults, in words" :=
  Parcels.stale.faults Schema.current
    == ["parcels has no column traking in the schema",
      "the schema's column parcels.tracking is not among the table's columns",
      "parcels (tracking) is unique in the schema and not here",
      "events.parcel refers to parcels in the schema and is not in its referredBy"]

-- What the author is sure of

--| "An owner's parcels" as plain list code.
def Depot.ownedBy (depot: Depot) (owner: Text): List Parcel := depot.parcels.filter (.owner == owner)

--| The query built with pipes means the plain function, on every database.
theorem ownedByIsTheQuery ∀ (owner: Text) (depot: Depot):
    (Parcels.table.all |> .where (Parcels.owner.is owner)).rows depot = depot.ownedBy owner :=
  Sql.Query.whereMeans Parcels.table.all (Parcels.owner.is owner) (.owner == owner) (p => cases) depot

--| What an owner is shown is theirs: whatever order a database answers
--| in and however it breaks ties, every parcel in the answer has that
--| owner.
theorem shownAreTheirs ∀ (owner: Text) (atLeast: Nat) (depot: Depot) (answer: List Parcel)
    (allowed: (parcelsOf owner atLeast).Allows depot answer) (parcel: Parcel)
    (shown: parcel ∈ answer):
    parcel.owner = owner :=
  let theirs := Parcels.table.all |> .where (Parcels.owner.is owner)
  let inQuery := Sql.Ordered.allowedFrom (parcelsOf owner atLeast) depot answer allowed parcel shown
  let heavy := Sql.Query.whereSound theirs (Parcels.grams.atLeast atLeast) depot parcel inQuery
  Sql.Column.isSound Parcels.owner owner parcel
    (Sql.Query.whereSound Parcels.table.all (Parcels.owner.is owner) depot parcel heavy.left).right

--| No two parcels share a code, in any depot whose keys are distinct.
theorem noSharedCode ∀ (depot: Depot)
    (sound: Parcels.table.sound depot = True) (first second: Parcel)
    (together: (first, second) ∈ depot.parcels.pairs):
    first.tracking ≠ second.tracking :=
  same =>
    let kept :=
      List.allMember (.kept depot.parcels) Parcels.table.uniques sound Parcels.tracking.unique (Inr (Inl byComputing))
    let apart := Sql.Unique.keptApart Parcels.tracking.unique depot.parcels kept first second together
    let clash := Sql.Unique.clashOfSame Parcels.tracking.unique first second byComputing (rewrite same)
    (Bool.falseNotTrue (Eq.trans apart.flipped clash)).impossible

--| And booking keeps it so: after any booking that was saved, the keys
--| are distinct.
theorem bookingKeepsCodes ∀ (depot after: Depot) (parcel: Parcel)
    (booked: (book parcel).apply depot = Ok after):
    Parcels.table.sound after = True :=
  (Sql.Table.insertSaved Parcels.table depot after parcel booked).right

--| Whatever parcel is booked, the row a database sends back for it reads
--| as that parcel: no column is read into the wrong field.
theorem parcelReadBack ∀ (parcel: Parcel): Parcels.table.read (Parcels.table.columns.map (.cell parcel)) = Ok parcel :=
  Parcels.table.readWritten parcel

--| A booking refused as taken has a cause one can read: some parcel
--| there shares the new one's id or tracking code.
theorem refusedBookingHasACause ∀ (depot: Depot) (parcel: Parcel) (name: Text)
    (sound: Parcels.table.sound depot = True)
    (refused: (book parcel).apply depot = Err (Taken name)):
    ∃ (other ∈ (Parcels.table.clashing parcel).rows depot) => other ∈ depot.parcels :=
  Parcels.table.insertTakenFound depot parcel name sound refused

--| Every delivered parcel has its event. No constraint in a database can
--| say this: it is kept only if every write keeps it.
def Depot.Recorded (depot: Depot): Prop :=
  ∀ (p ∈ depot.parcels) => p.delivered = True → ∃ (e ∈ depot.events) => e.parcel = p.id

--| Delivering keeps it. The two writes' theorems say what the depot is
--| afterwards: the parcels with that id marked, and one more event. A
--| parcel afterwards is an old one, marked or not: if marked, the new
--| event is its; if not, it was delivered before and its old event is
--| still there.
theorem deliverRecorded ∀ (depot after: Depot) (id event: Nat) (before: depot.Recorded)
    (done: (deliver id event).apply depot = Ok after):
    after.Recorded :=
  let mark := Parcels.table.set [Parcels.delivered.to True] (Parcels.id.is id)
  let log := Events.table.insert { id = event, parcel = id, kind = "delivered" }
  match Sql.Write.thenSaved mark log depot after done with
    | Witness middle (Both marked logged) =>
      let isMiddle :=
        (Sql.Table.setSaved Parcels.table depot middle [Parcels.delivered.to True] (Parcels.id.is id) marked).left
      let isAfter :=
        (Sql.Table.insertSaved Events.table middle after { id = event, parcel = id, kind = "delivered" } logged).left
      (rewrite isAfter, isMiddle then
        (p member wasDelivered =>
          let wasOld :=
            List.memMapElim
              (r => if (Parcels.id.is id).holds r then Sql.Change.all [Parcels.delivered.to True] r else r)
              p
              depot.parcels
              member
          match wasOld with
            | Witness old (oldMember, same) =>
              match isIt: (Parcels.id.is id).holds old with
                | True => (
                  { id = event, parcel = id, kind = "delivered" },
                  Inl byComputing,
                  (rewrite <- same then (Sql.Column.isSound Parcels.id id old isIt).flipped)
                )
                | False =>
                  let unchanged: old = p := same
                  match before old oldMember (rewrite unchanged then wasDelivered) with
                    | (e, eMember, eIsIts) => (e, Inr eMember, rewrite <- unchanged then eIsIts)))

-- Two tables at once, and totals: eight things the service asks.

type Label = { tracking: Text, courier: Text }

--| A parcel's code with its courier's name; no row while it has none.
def labelOf (id: Nat): Sql.Rows Depot Label :=
  parcelById id
    |> .join Couriers.table.all Depot.carriedBy.toTarget
    |> .select
      (Sql.choose ((tracking courier: Text) => { tracking, courier })
        |> .of Parcels.tracking.ofLeft
        |> .of Couriers.name.ofRight)

--| Every parcel, with its courier if it has one.
def manifest: Sql.From Depot (Sql.Joined Parcel (Option Courier)) :=
  Parcels.table.all |> .leftJoin Couriers.table.all Depot.carriedBy.toTarget

--| The parcels nothing has happened to yet.
def untouched: Sql.Query Depot Parcel := Parcels.table.all |> .whereNone Events.table.all Depot.eventOf.fromTarget

--| What happened to an owner's parcels, newest first.
def historyOf (owner: Text): Sql.Sorted Depot Event Event :=
  Events.table.all
    |> .whereAny (Parcels.table.all |> .where (Parcels.owner.is owner)) Depot.eventOf.toTarget
    |> .sortBy Events.id.descending

--| How many parcels each courier carries, a courier with none included.
def loads: Sql.Sorted Depot (Sql.Group Nat Nat) (Sql.Group Nat Nat) :=
  Couriers.table.all
    |> .leftJoin Parcels.table.all Depot.carriedBy.fromTarget
    |> .groupBy Couriers.id.ofLeft Parcels.id.ifAny.counted
    |> .sortBy Sql.byKey.ascending

--| The owners whose parcels weigh `grams` or more together.
def heavyOwners (grams: Int): Sql.Groups Depot Text (Option Int) :=
  Parcels.table.all |> .groupBy Parcels.owner.expr Parcels.grams.expr.sum |> .having (Sql.atLeast grams)

--| The three heaviest parcels.
def heaviest: Sql.Sorted Depot Parcel Parcel :=
  Parcels.table.all |> .sortBy Parcels.grams.descending |> .thenBy Parcels.id.ascending |> .limit 3

--| Whether an owner still waits for a parcel.
def waits (owner: Text): Sql.Rows Depot Bool :=
  Parcels.table.all |> .where (Parcels.owner.is owner) |> .where (Parcels.delivered.is False) |> .any

def busy: Depot := {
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

test "a parcel with its courier's name, or nothing while it has none" :=
  (labelOf 1).run busy == [{ tracking = "SW1", courier = "Swift" }] ∧ (labelOf 2).run busy == []

test "every parcel, with its courier if any" :=
  (manifest.run busy).map (row => (row.left.id, row.right.map .name))
    == [(1, Some "Swift"), (2, None), (3, Some "Swift"), (4, Some "Hare"), (5, None)]

test "parcels with no event yet" := (untouched.run busy).map .id == [1, 4]

test "an owner's history, newest first" := ((historyOf "bob").run busy).map .id == [4, 3, 2]

test "each courier's load, zero included" :=
  loads.run busy == [{ key = 7, total = 2 }, { key = 8, total = 1 }, { key = 9, total = 0 }]

test "owners over a weight" := (heavyOwners 1500).run busy == [{ key = "bob", total = Some 1700 }]

test "the three heaviest, ties by id" := (heaviest.run busy).map .id == [1, 5, 3]

test "does an owner still wait" := (waits "ada").run busy == [True] ∧ (waits "bob").run busy == [False]

test "what the eight send" :=
  (labelOf 1).statement.text
    == "select \"l\".\"tracking\", \"r\".\"name\" from (select \"id\", \"tracking\", \"owner\", \"grams\", \"courier\", \"delivered\" from \"parcels\" where \"id\" = $1) as \"l\" join (select \"id\", \"name\" from \"couriers\") as \"r\" on \"l\".\"courier\" = \"r\".\"id\""
    ∧ manifest.statement.text
      == "select \"l\".\"id\", \"l\".\"tracking\", \"l\".\"owner\", \"l\".\"grams\", \"l\".\"courier\", \"l\".\"delivered\", \"r\".\"id\", \"r\".\"name\" from (select \"id\", \"tracking\", \"owner\", \"grams\", \"courier\", \"delivered\" from \"parcels\") as \"l\" left join (select \"id\", \"name\" from \"couriers\") as \"r\" on \"l\".\"courier\" = \"r\".\"id\""
    ∧ untouched.statement.text
      == "select \"id\", \"tracking\", \"owner\", \"grams\", \"courier\", \"delivered\" from \"parcels\" where not exists (select 1 from (select \"id\", \"parcel\", \"kind\" from \"events\") as \"sub\" where \"sub\".\"parcel\" = \"parcels\".\"id\")"
    ∧ (historyOf "bob").statement.text
      == "select \"id\", \"parcel\", \"kind\" from \"events\" where exists (select 1 from (select \"id\", \"tracking\", \"owner\", \"grams\", \"courier\", \"delivered\" from \"parcels\" where \"owner\" = $1) as \"sub\" where \"sub\".\"id\" = \"events\".\"parcel\") order by \"id\" desc"
    ∧ loads.statement.text
      == "select \"l\".\"id\", count(\"r\".\"id\") from (select \"id\", \"name\" from \"couriers\") as \"l\" left join (select \"id\", \"tracking\", \"owner\", \"grams\", \"courier\", \"delivered\" from \"parcels\") as \"r\" on \"l\".\"id\" = \"r\".\"courier\" group by \"l\".\"id\" order by 1"
    ∧ (heavyOwners 1500).statement.text
      == "select \"owner\", cast(sum(\"grams\") as bigint) from \"parcels\" group by \"owner\" having (cast(sum(\"grams\") as bigint) >= $1)"
    ∧ heaviest.statement.text
      == "select \"id\", \"tracking\", \"owner\", \"grams\", \"courier\", \"delivered\" from \"parcels\" order by \"grams\" desc, \"id\" limit $1"
    ∧ (waits "ada").statement.text
      == "select exists (select 1 from \"parcels\" where (\"owner\" = $1) and (\"delivered\" = $2))"

-- What the author is sure of, across tables

--| The history shown to an owner is of their own parcels: whatever a
--| database answers, each event shown is of a parcel of that owner.
theorem historyIsTheirs ∀ (owner: Text) (depot: Depot) (answer: List Event)
    (allowed: (historyOf owner).Allows depot answer) (event: Event)
    (shown: event ∈ answer):
    ∃ (parcel ∈ depot.parcels) => parcel.owner = owner ∧ parcel.id = event.parcel :=
  let theirs := Parcels.table.all |> .where (Parcels.owner.is owner)
  match Sql.Sorted.allowedFrom (historyOf owner) depot answer allowed event shown with
    | (row, inRows, same) =>
      let isRow: row = event := same
      match (Sql.Query.whereAnyMeans Events.table.all theirs Depot.eventOf.toTarget depot row).forward inRows with
        | (pair, joined, isLeft) =>
          let sound := Sql.Query.joinSound Events.table.all theirs Depot.eventOf.toTarget depot pair joined
          let owned := Sql.Query.whereSound Parcels.table.all (Parcels.owner.is owner) depot pair.right sound.right.left
          let goes: Depot.eventOf.toTarget.matches event pair.right = True :=
            rewrite <- isRow, <- isLeft then sound.right.right
          let sameId: pair.right.id = event.parcel := cases
          (pair.right, owned.left, Both (Sql.Column.isSound Parcels.owner owner pair.right owned.right) sameId)

--| The manifest leaves no parcel out, carried or not.
theorem manifestHasAll ∀ (depot: Depot) (parcel: Parcel)
    (booked: parcel ∈ depot.parcels):
    ∃ (row ∈ manifest.rows depot) => row.left = parcel :=
  Sql.Query.leftJoinKeeps Parcels.table.all Couriers.table.all Depot.carriedBy.toTarget depot parcel booked

--| And it lists a carried parcel once: where couriers' ids are distinct,
--| a parcel whose courier is there goes with exactly one courier.
theorem carriedOnce ∀ (depot: Depot) (parcel: Parcel) (courier: Nat)
    (sound: Couriers.table.sound depot = True)
    (carried: parcel.courier = Some courier)
    (present: Depot.carriedBy.present depot parcel = True):
    (depot.couriers.filter (Depot.carriedBy.toTarget.matches parcel)).length = 1 :=
  let kept := List.allMember (.kept depot.couriers) Couriers.table.uniques sound Couriers.id.unique (Inl byComputing)
  Sql.Link.findsOne Depot.carriedBy depot parcel kept (rewrite carried) present

--| Counting parcels courier by courier counts each parcel once.
theorem countsCoverParcels ∀ (depot: Depot):
    List.sum (((Parcels.table.all.groupBy Parcels.courier.expr Sql.count).rows depot).map (group => group.total))
      = depot.parcels.length :=
  Sql.From.countsAddUp Parcels.table.all.asFrom Parcels.courier.expr depot

-- What the pipes can't say is written as SQL text, read against the
-- schema when this file is checked: `fits = byDecision` fails, with the
-- place in the text, when a table, a column, a parameter's type or a
-- column of the answer is wrong. Values are `$1`, `$2`, given apart.

type Latest = { parcel: Nat, kind: Text }

-- The latest event of each parcel.
def latestEvents: Sql.Checked Schema.current () Latest := {
  written = {
    text = "select distinct on (parcel) parcel, kind from events order by parcel, id desc",
    given = Sql.Given.none,
    shape = Sql.Shape.of ((parcel: Nat) (kind: Text) => { parcel, kind })
      |> .column "parcel" .parcel
      |> .column "kind" .kind
  },
  fits = byDecision
}

type Job = { id: Nat, tracking: Text }

-- Parcels waiting for a courier, for several workers at once: each takes
-- rows no other has locked.
def waiting: Sql.Checked Schema.current (Bool, Nat) Job := {
  written = {
    text = "select id, tracking from parcels where delivered = $1 and courier is null order by id limit $2 for update skip locked",
    given = Sql.Given.one.and Sql.Given.one,
    shape = Sql.Shape.of ((id: Nat) (tracking: Text) => { id, tracking })
      |> .column "id" .id
      |> .column "tracking" .tracking
  },
  fits = byDecision
}

type Carried = { tracking: Text, courier: Option Text }

-- Every parcel with its courier's name, if it has one: the name may be
-- null after a left join, so `courier: Text` would not check.
def carried: Sql.Checked Schema.current () Carried := {
  written = {
    text = "select p.tracking, c.name as courier from parcels p left join couriers c on p.courier = c.id",
    given = Sql.Given.none,
    shape = Sql.Shape.of ((tracking: Text) (courier: Option Text) => { tracking, courier })
      |> .column "tracking" .tracking
      |> .column "courier" .courier
  },
  fits = byDecision
}

type Heaviest = { owner: Text, tracking: Text, grams: Nat }

-- Each owner's heaviest parcels, as many as asked for.
def heaviestByOwner: Sql.Checked Schema.current Nat Heaviest := {
  written = {
    text = "with ranked as (select owner, tracking, grams, row_number() over (partition by owner order by grams desc) as place from parcels) select owner, tracking, grams from ranked where place <= $1",
    given = Sql.Given.one,
    shape = Sql.Shape.of ((owner tracking: Text) (grams: Nat) => { owner, tracking, grams })
      |> .column "owner" .owner
      |> .column "tracking" .tracking
      |> .column "grams" .grams
  },
  fits = byDecision
}

test "a written statement is sent as its text, with the values apart" :=
  waiting.statement (False, 10)
    == {
      text = "select id, tracking from parcels where delivered = $1 and courier is null order by id limit $2 for update skip locked",
      values = [Sql.Value.Flag False, Sql.Value.Whole 10]
    }

test "its answer is read into the record" :=
  carried.answer [("tracking", 25), ("courier", 25)] [[Some "SW1", Some "Swift"], [Some "SW2", None]]
    == Ok [{ tracking = "SW1", courier = Some "Swift" }, { tracking = "SW2", courier = None }]

test "a mistake in the text is found when the file is checked, and says where" :=
  { waiting.written | text = "select id, trackng from parcels where delivered = $1 limit $2" }.faults Schema.current
    == ["no column trackng; the nearest is tracking: at character 11, before `trackng from`, in \"select id, trackng from parcels where delivered = $1 limit $2\""]
    ∧ { waiting.written | text = "select id, tracking from parcels where owner = $1 limit $2" }.faults Schema.current
      == ["`$1` is used with parcels.owner, text, and is given boolean: at character 47, before `$1 limit $2`, in \"select id, tracking from parcels where owner = $1 limit $2\""]
    ∧ ({ waiting.written | text = "update parcels set delivered = $1 where id = $2" }.faults Schema.current).length == 1
