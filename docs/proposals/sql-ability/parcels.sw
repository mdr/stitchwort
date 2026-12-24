-- The parcel service on a hand-made `Db` ability (docs/proposals/sql-ability.md):
-- the ability, its model and recording handlers, the service with its routes
-- and `main`, tests that need no database, and theorems about whole handlers
-- and about the whole service. The tables are those of
-- examples/accept/sql-parcels.sw. `Db` stands for what the library would call
-- `Sql`: a program can't add to the library's `Sql` namespace, so here
-- `Db.rows query` stands for `query.fetch` and `Db.save write` for `write.save`.
--
--   $ stitchwort test parcels.sw
import Std (Env, Fail, Http, IO, Ord, SafeNat, Secret, Throw)
import Std.Http (ApiError, Hole, Path, Request, Response, Route, Status)
import Std.Http.Method (Get, Post)
import Db.Order (Kept, Reversed)
import Db.Answer (Known, Cells)
import Db.Mark (Begin, Commit, TakeBack)
import Std (Bool, Exists, List, Nat, Option, Result, Sql, Text, byDecision)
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

-- ── The library part: what `Std.Sql` would gain ──────────────────────────

--| Which of the answers a database may give the model gives: an unordered
--| query's rows as the model keeps them, or the other way round. Tied rows
--| of an ordered query follow it too.
type Db.Order = | Kept | Reversed

def Db.Order.arrange (order: Db.Order) (rows: List a): List a := match order with
  | Kept => rows
  | Reversed => rows.reverse

--| A read: what is sent, and what it means on the model. Pipes, ordered
--| queries, totals and checked SQL text all become one of these.
type Db.Reading (db: Type) (a: Type) = {
  statement: Sql.Statement,
  means: Db.Order → db → a
}

--| What a handler answers a read with: the model's state (a model reads
--| nothing back), or a real database's cells.
type Db.Answer (db: Type) =
  | Known (state: db) (order: Db.Order)
  | Cells (rows: List (List Sql.Value))

type Db.Mark = | Begin | Commit | TakeBack

--| The database `db`, by its model type. The three operations are the
--| library's own: a program uses `fetch`, `save` and `Db.transaction`.
ability Db (db: Type) where
  ask: Sql.Statement → {Db db} Db.Answer db
  write: Sql.Write db → {Db db} Result () Sql.Clash
  mark: Db.Mark → {Db db} ()

--| The read's answer. (With a real database the cells are read back as an
--| `a`; this probe has no reader, so that branch fails.)
def Db.Reading.fetch (reading: Db.Reading db a): {Db db, Fail} a := match Db.ask reading.statement with
  | Known state order => reading.means order state
  | Cells _ => Fail.fail "this probe reads no cells"

def Db.Reading.of (query: Sql.Query db row): Db.Reading db (List row) :=
  { statement = query.statement, means = order state => order.arrange (query.rows state) }

def Db.Reading.ofOrdered (ordered: Sql.Ordered db row out): Db.Reading db (List out) := {
  statement = ordered.statement,
  means = order state => ordered.cut ((order.arrange (ordered.rows state)).sortOn ordered.rank)
}

--| The query's rows, in an order that means nothing.
def Db.rows (query: Sql.Query db row): {Db db, Fail} List row := (Db.Reading.of query).fetch

--| The rows in the query's order; tied rows either way round.
def Db.sorted (ordered: Sql.Ordered db row out): {Db db, Fail} List out := (Db.Reading.ofOrdered ordered).fetch

--| Saves the write, all of it or none: `Err` is the constraint that refused it.
def Db.save (write: Sql.Write db): {Db db} Result () Sql.Clash := Db.write write

--| Runs `body` as one transaction: everything it saved is kept if it
--| returns, and taken back if it throws or fails. Only the database, `Fail`
--| and the body's own `Throw` may happen inside.
def Db.transaction (body: () → {Db db, Fail, Throw r} a): {Db db, Fail, Throw r} a :=
  Db.mark Begin
  match Fail.toResult (() => Throw.toResult body) with
    | Ok (Ok value) =>
      Db.mark Commit
      value
    | Ok (Err refusal) =>
      Db.mark TakeBack
      Throw.throw refusal
    | Err why =>
      Db.mark TakeBack
      Fail.fail why

--| The model's state, and the states to go back to: one for each
--| transaction that is open.
type Db.World (db: Type) = { now: db, kept: List db, order: Db.Order }

def Db.World.marked (world: Db.World db): Db.Mark → Db.World db
  | Begin => { world | kept = [world.now, ..world.kept] }
  | Commit => { world | kept = world.kept.drop 1 }
  | TakeBack =>
    match world.kept with
      | [] => world
      | [before, ..rest] => { world | now = before, kept = rest }

--| Answers `prog` from the model, starting at `start`: the state left and
--| the result. No database, so a test computes and a proof can too.
def Db.onModel (start: db) (order: Db.Order) (prog: () → {Db db | e} a): {e} (db, a) :=
  let go: Db.World db → {e} (db, a) :=
    handle prog() with
      | return result => world => (world.now, result)
      | Db.ask statement, resume => world => resume (Known world.now world.order) world
      | Db.write write, resume => world =>
        match write.apply world.now with
          | Ok after => resume (Ok ()) { world | now = after }
          | Err clash => resume (Err clash) world
      | Db.mark mark, resume => world => resume () (world.marked mark)
  go { now = start, kept = [], order }

--| Passes everything on to the database outside, and says what was sent.
def Db.recording (prog: () → {Db db | e} a): {Db db | e} (List Text, a) :=
  let go: List Text → {Db db | e} (List Text, a) :=
    handle prog() with
      | return result => sent => (sent, result)
      | Db.ask statement, resume => sent => resume (Db.ask statement) (sent ++ [statement.text])
      | Db.write write, resume => sent => resume (Db.write write) (sent ++ write.steps.map (.statement.text))
      | Db.mark mark, resume => sent =>
        let word := match mark with
          | Begin => "begin"
          | Commit => "commit"
          | TakeBack => "take back"
        resume (Db.mark mark) (sent ++ [word])
  go []

-- ── The service ──────────────────────────────────────────────────────────

def parcelById (id: Nat): Sql.Query Depot Parcel := Parcels.table.all |> .where (Parcels.id.is id)

def parcelsOf (owner: Text): Sql.Ordered Depot Parcel Parcel :=
  Parcels.table.all |> .where (Parcels.owner.is owner) |> .orderBy Parcels.grams.ascending

def carriedBy (courier: Nat): Sql.Query Depot Parcel := Parcels.table.all |> .where (Parcels.courier.is (Some courier))

--| The grams each courier carries, by courier. Pipes can't say a total yet,
--| so this is SQL text with its meaning beside it, written by hand: the
--| place checked SQL text (D4202) will fill, and until then the one read
--| here whose meaning nothing checks against its text.
def gramsByCourier: Db.Reading Depot (List (Nat, Nat)) := {
  statement = {
    text = "select courier, sum(grams) from parcels where courier is not null group by courier order by courier",
    values = []
  },
  means = order depot =>
    (depot.parcels.filterMap .courier).sort.dedupAdjacent.map (courier =>
      (courier, (depot.parcels.filter (.courier == Some courier)).sumBy .grams))
}

def deliver (id: Nat): Sql.Write Depot :=
  Parcels.table.set [Parcels.delivered.to True] (Parcels.id.is id)
    |> .then (Events.table.insert { id, parcel = id, kind = "delivered" })

@[json]
type Booking = { id: SafeNat, tracking: Text, owner: Text, grams: SafeNat }

def Booking.parcel (booking: Booking): Parcel := {
  id = booking.id.toNat,
  tracking = booking.tracking,
  owner = booking.owner,
  grams = booking.grams.toNat,
  courier = None,
  delivered = False
}

def Paths.parcel: Path Nat := Path.from "parcels" |> .hole (Hole.nat "id")

--| One statement, outside any transaction: the clash is the database's answer.
def book (booking: Booking): {Db Depot, Throw ApiError} Response :=
  match Db.save (Parcels.table.insert booking.parcel) with
    | Ok _ => Http.created booking.tracking
    | Err _ => Http.refuse Status.conflict "taken" "a parcel has that number or that tracking code"

--| Reads, decides and writes, as one transaction.
def delivered (id: Nat): {Db Depot, Fail, Throw ApiError} Response := Db.transaction (() =>
  match Db.rows (parcelById id) with
    | [] => Http.refuse Status.notFound "no_such_parcel" "no parcel has that number"
    | [parcel, .._] =>
      match Db.save (deliver id) with
        | Ok _ => Http.ok parcel.tracking
        | Err _ => Http.refuse Status.conflict "already_delivered" "that parcel was delivered before")

--| An owner's parcels, as the handler reads them.
def shown (owner: Text): {Db Depot, Fail} List Parcel := Db.sorted (parcelsOf owner)

def listed (owner: Text): {Db Depot, Fail} Response := Http.ok ((shown owner).map .tracking)

def carried (courier: Nat): {Db Depot, Fail} Response := Http.ok "${(Db.rows (carriedBy courier)).sumBy .grams}"

def totals: {Db Depot, Fail} Response := Http.ok (gramsByCourier.fetch.map (total => "${total.fst}: ${total.snd}"))

def respond (request: Request): {Throw ApiError, Fail, Db Depot} Response :=
  Http.Routes.respond
    [
      Route.on Post (Path.from "parcels" |> .body Booking) book,
      Route.on Post (Paths.parcel |> .at "delivery") delivered,
      Route.on Get (Path.from "owners" |> .hole (Hole.text "owner") |> .at "parcels") listed,
      Route.on Get (Path.from "couriers" |> .hole (Hole.nat "id") |> .at "grams") carried,
      Route.fixed Get (Path.from "couriers" |> .at "grams") (() => totals)
    ]
    request

-- ── Tests: no database ───────────────────────────────────────────────────

def depot: Depot := {
  parcels = [
    { id = 1, tracking = "SW1", owner = "ada", grams = 1200, courier = Some 7, delivered = False },
    { id = 2, tracking = "SW2", owner = "ada", grams = 20, courier = None, delivered = False },
    { id = 3, tracking = "SW3", owner = "bob", grams = 500, courier = Some 7, delivered = False }
  ],
  couriers = [{ id = 7, name = "Swift" }, { id = 8, name = "Hare" }],
  events = []
}

--| The answers to `requests` in turn, and the depot afterwards.
def served (order: Db.Order) (requests: List Request): (Depot, List (Nat, Text)) := Db.onModel depot order (() =>
  requests.map (request =>
    let response := Http.answer respond request
    (response.status.code, response.body.toText.getOr "")))

def booking (id: SafeNat) (tracking: Text): Request :=
  Http.Test.post "/parcels" ({ id, tracking, owner = "cy", grams = 5 }: Booking)

def deliver2: Request := Http.Test.request Post "/parcels/2/delivery" "".utf8

test "booked, and a code already taken is a 409" :=
  (served Kept [booking 4 "SW4", booking 5 "SW1"]).snd.map .fst == [201, 409]

test "delivered once with its event, then a 409, and a 404 for no parcel" :=
  let (after, answers) := served Kept [deliver2, deliver2, Http.Test.request Post "/parcels/9/delivery" "".utf8]
  answers.map .fst == [200, 409, 404]
    ∧ after.events.map .parcel == [2]
    ∧ (after.parcels.filter .delivered).map .id == [2]

test "an owner's parcels, lightest first, whichever way the database answers" :=
  (served Kept [Http.Test.get "/owners/ada/parcels"]).snd == [(200, "[\"SW2\",\"SW1\"]")]
    ∧ (served Reversed [Http.Test.get "/owners/ada/parcels"]).snd == [(200, "[\"SW2\",\"SW1\"]")]

test "a courier's grams" := (served Reversed [Http.Test.get "/couriers/7/grams"]).snd == [(200, "\"1700\"")]

test "a total for each courier" := (served Kept [Http.Test.get "/couriers/grams"]).snd == [(200, "[\"7: 1700\"]")]

test "an unordered answer changes with the order, so a test that leans on it is found out" :=
  (Db.onModel depot Kept (() => Fail.toResult (() => (Db.rows (carriedBy 7)).map .id))).snd == Ok [1, 3]
    ∧ (Db.onModel depot Reversed (() => Fail.toResult (() => (Db.rows (carriedBy 7)).map .id))).snd == Ok [3, 1]

test "what a delivery sends" :=
  (Db.onModel depot Kept (() => Db.recording (() => Http.answer respond deliver2))).snd.fst
    == ["begin",
      "select \"id\", \"tracking\", \"owner\", \"grams\", \"courier\", \"delivered\" from \"parcels\" where \"id\" = $1",
      "update \"parcels\" set \"delivered\" = $1 where \"id\" = $2",
      "insert into \"events\" (\"id\", \"parcel\", \"kind\") values ($1, $2, $3) on conflict do nothing returning \"id\"",
      "commit"]

-- ── Laws the library would hold ──────────────────────────────────────────

theorem Db.Order.arrangePerm ∀ (order: Db.Order) (rows: List a): List.Perm (order.arrange rows) rows := match order with
  | Kept => List.permRefl rows
  | Reversed => List.reversePerm rows

--| Whatever order the model answers in, it is an answer a database may give.
theorem Db.Reading.ofAllowed ∀ (query: Sql.Query db row) (order: Db.Order) (state: db):
    query.Allows state ((Db.Reading.of query).means order state) :=
  order.arrangePerm (query.rows state)

theorem Db.Reading.ofOrderedAllowed ∀ (ordered: Sql.Ordered db row out) (order: Db.Order) (state: db):
    ordered.Allows state ((Db.Reading.ofOrdered ordered).means order state) :=
  let arranged := order.arrange (ordered.rows state)
  let whole: ordered.AllowsWhole state (arranged.sortOn ordered.rank) :=
    Both
      (List.permTrans _ _ _ (List.sortOnPerm arranged ordered.rank) (order.arrangePerm (ordered.rows state)))
      (List.sortBySorted
        (first second => Ord.compare (ordered.rank first) (ordered.rank second))
        (first second => Ord.leTotal (ordered.rank first) (ordered.rank second))
        arranged)
  Witness (arranged.sortOn ordered.rank) (Both whole byComputing)

--| A read under the model is the read's meaning, and changes nothing.
theorem Db.fetchOnModel ∀ (reading: Db.Reading db a) (order: Db.Order) (state: db):
    Db.onModel state order (() => Fail.toResult (() => reading.fetch)) = (state, Ok (reading.means order state)) :=
  byComputing

-- ── What the author is sure of ───────────────────────────────────────────

--| Only this owner's parcels are ever answered: whatever the depot holds
--| and whichever way the database orders its answer.
theorem shownAreTheirs ∀ (owner: Text) (depot: Depot) (order: Db.Order) (answer: List Parcel)
    (answered: (Db.onModel depot order (() => Fail.toResult (() => shown owner))).snd = Ok answer) (parcel: Parcel)
    (given: parcel ∈ answer):
    parcel.owner = owner :=
  let allowed := Db.Reading.ofOrderedAllowed (parcelsOf owner) order depot
  let inQuery :=
    Sql.Ordered.allowedRows
      (parcelsOf owner)
      depot
      answer
      (r => byComputing)
      (rewrite <- Result.okInjective answered then allowed)
      parcel
      given
  Sql.Column.isSound Parcels.owner owner parcel
    (Sql.Query.whereSound Parcels.table.all (Parcels.owner.is owner) depot parcel inQuery).right

--| Every delivered parcel has its event. No constraint in a database can
--| say this: it is kept only if every write keeps it.
def Depot.Recorded (depot: Depot): Prop :=
  ∀ (p ∈ depot.parcels) => p.delivered = True → ∃ (e ∈ depot.events) => e.parcel = p.id

--| The write keeps it (as in examples/accept/sql-parcels.sw).
theorem deliverRecorded ∀ (depot after: Depot) (id: Nat) (before: depot.Recorded)
    (done: (deliver id).apply depot = Ok after):
    after.Recorded :=
  let mark := Parcels.table.set [Parcels.delivered.to True] (Parcels.id.is id)
  let log := Events.table.insert { id, parcel = id, kind = "delivered" }
  match Sql.Write.thenSaved mark log depot after done with
    | Witness middle (Both marked logged) =>
      let isMiddle :=
        (Sql.Table.setSaved Parcels.table depot middle [Parcels.delivered.to True] (Parcels.id.is id) marked).left
      let isAfter :=
        (Sql.Table.insertSaved Events.table middle after { id, parcel = id, kind = "delivered" } logged).left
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
                  { id, parcel = id, kind = "delivered" },
                  Inl byComputing,
                  (rewrite <- same then (Sql.Column.isSound Parcels.id id old isIt).flipped)
                )
                | False =>
                  let unchanged: old = p := same
                  match before old oldMember (rewrite unchanged then wasDelivered) with
                    | (e, eMember, eIsIts) => (e, Inr eMember, rewrite <- unchanged then eIsIts)))

--| The depot the delivery handler leaves, whatever it answered.
def afterDelivery (depot: Depot) (order: Db.Order) (id: Nat): Depot :=
  (Db.onModel depot order (() => Fail.toResult (() => Throw.toResult (() => delivered id)))).fst

--| The whole handler keeps it, with its refusals: answered 200, 404 or
--| 409, every delivered parcel still has its event. Proof idea: split on
--| what the read found and on whether the write was saved; a refusal
--| leaves the depot it began with.
theorem deliveredKeepsRecorded ∀ (depot: Depot) (order: Db.Order) (id: Nat) (before: depot.Recorded):
    (afterDelivery depot order id).Recorded :=
  match found: order.arrange ((parcelById id).rows depot) with
    | [] => before
    | [parcel, ..rest] =>
      match saved: (deliver id).apply depot with
        | Ok after => deliverRecorded depot after id before saved
        | Err clash => before

-- ── The whole service ────────────────────────────────────────────────────

--| A booking keeps the rule: the new parcel isn't delivered.
theorem bookRecorded ∀ (depot after: Depot) (booking: Booking) (before: depot.Recorded)
    (done: (Parcels.table.insert booking.parcel).apply depot = Ok after):
    after.Recorded :=
  let isAfter := (Sql.Table.insertSaved Parcels.table depot after booking.parcel done).left
  (rewrite isAfter then
    (p member wasDelivered =>
      match member with
        | Inl same =>
          let bad: booking.parcel.delivered = True := rewrite same then wasDelivered
          (Bool.falseNotTrue bad).impossible
        | Inr old => before p old wasDelivered))

--| Whatever is asked of the service, every delivered parcel still has its
--| event: each route's handler keeps the rule, and so do the library's
--| 404 and 405 and a body that doesn't read. Proof idea: the law of whole
--| services (`Http.Routes.everyRespond`), one proof for each route.
theorem everyRequestKeepsRecorded ∀ (depot: Depot) (order: Db.Order) (request: Request) (before: depot.Recorded):
    ((Db.onModel depot order (() =>
      Fail.toResult (() =>
        Throw.toResult (() =>
          Http.Routes.respondUnchecked
            [
              Route.on Post (Path.from "parcels" |> .body Booking) book,
              Route.on Post (Paths.parcel |> .at "delivery") delivered,
              Route.on Get (Path.from "owners" |> .hole (Hole.text "owner") |> .at "parcels") listed,
              Route.on Get (Path.from "couriers" |> .hole (Hole.nat "id") |> .at "grams") carried,
              Route.fixed Get (Path.from "couriers" |> .at "grams") (() => totals)
            ]
            request)))).fst).Recorded :=
  Http.Routes.everyRespond
    [
      Route.on Post (Path.from "parcels" |> .body Booking) book,
      Route.on Post (Paths.parcel |> .at "delivery") delivered,
      Route.on Get (Path.from "owners" |> .hole (Hole.text "owner") |> .at "parcels") listed,
      Route.on Get (Path.from "couriers" |> .hole (Hole.nat "id") |> .at "grams") carried,
      Route.fixed Get (Path.from "couriers" |> .at "grams") (() => totals)
    ]
    request
    (run => ((Db.onModel depot order (() => Fail.toResult (() => Throw.toResult run))).fst).Recorded)
    before
    (allowed => before)
    (
      Http.Route.onKeeps _ _ _ _ _
        (booking =>
          match saved: (Parcels.table.insert booking.parcel).apply depot with
            | Ok after => bookRecorded depot after booking before saved
            | Err clash => before)
        (error refused => before),
      Http.Route.onKeeps _ _ _ _ _
        (id =>
          match found: order.arrange ((parcelById id).rows depot) with
            | [] => before
            | [parcel, ..rest] =>
              match saved: (deliver id).apply depot with
                | Ok after => deliverRecorded depot after id before saved
                | Err clash => before)
        (error refused => before),
      Http.Route.onKeeps _ _ _ _ _ (owner => before) (error refused => before),
      Http.Route.onKeeps _ _ _ _ _ (id => before) (error refused => before),
      Http.Route.fixedKeeps _ _ _ _ _ before,
      ()
    )

-- ── A storage ability of the service's own, over the database ────────────

--| What one part of the service may ask of its storage, in its own words.
ability Store where
  find: Nat → {Store} Option Parcel
  add: Parcel → {Store} Result () Sql.Clash

--| The storage as queries and writes on the depot.
def Store.inDepot (prog: () → {Store, Db Depot, Fail | e} a): {Db Depot, Fail | e} a :=
  handle prog() with
    | return result => result
    | Store.find id, resume => resume (Db.rows (parcelById id)).head
    | Store.add parcel, resume => resume (Db.save (Parcels.table.insert parcel))

def ownerOf (id: Nat): {Store} Option Text := (Store.find id).map .owner

test "the service's own storage, answered through the database's model" :=
  (Db.onModel depot Reversed (() => Fail.toResult (() => Store.inDepot (() => ownerOf 3)))).snd == Ok (Some "bob")

--| What `Store.find` means, through both handlers, by computing.
theorem findMeans ∀ (depot: Depot) (order: Db.Order) (id: Nat):
    (Db.onModel depot order (() => Fail.toResult (() => Store.inDepot (() => Store.find id)))).snd
      = Ok (order.arrange ((parcelById id).rows depot)).head :=
  byComputing

-- ── `main`: the connection ───────────────────────────────────────────────

--| Where the database is. The password never leaves its `Secret`.
type Db.Settings = {
  host: Text,
  port: Nat,
  database: Text,
  user: Text,
  password: Option Secret
}

--| The settings from `PREFIX_HOST`, `PREFIX_PORT`, `PREFIX_NAME`, `PREFIX_USER` and `PREFIX_PASSWORD`.
def Db.Settings.read (prefix: Text): {Env, Fail} Db.Settings :=
  let port := Env.getOr "${prefix}_PORT" "5432"
  {
    host = Env.getOr "${prefix}_HOST" "localhost",
    port = (port.toNat.filter (n => n ≤ 65535)).orFail "${prefix}_PORT: expected a number up to 65535, got '${port}'",
    database = (Env.get "${prefix}_NAME").orFail "${prefix}_NAME: not set",
    user = (Env.get "${prefix}_USER").orFail "${prefix}_USER: not set",
    password = Secret.fromEnv "${prefix}_PASSWORD"
  }

--| Stands where the handler over a PostgreSQL connection will: the same
--| type, and every operation a `Fail`, as a lost database would be.
def Db.connected (settings: Db.Settings) (schema: Sql.Schema) (prog: () → {Db db, IO, Fail | e} a): {IO, Fail | e} a :=
  handle prog() with
    | return result => result
    | Db.ask statement, resume => Fail.fail "no database at ${settings.host}: this probe has no client"
    | Db.write write, resume => Fail.fail "no database at ${settings.host}: this probe has no client"
    | Db.mark mark, resume => Fail.fail "no database at ${settings.host}: this probe has no client"

def main(): {IO, Fail, Partial} () := Env.real (() =>
  let settings := Db.Settings.read "PARCELS_DB"
  Db.connected settings Schema.current (() => Http.serveWith (port := 8080) respond))
