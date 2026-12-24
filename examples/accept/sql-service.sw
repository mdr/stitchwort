-- A parcel service on the `Sql` ability (docs/proposals/sql-ability.md): the
-- handlers read, decide and write through `fetch`, `save` and
-- `Sql.transaction`; the tests answer them from a `Depot` value, with no
-- database; and the theorems are about the handlers as written, and about
-- every request the service can be sent. sql-parcels.sw goes through the
-- library piece by piece; this is a service made of it.
--
-- A parcel's number is made by the database (`made` in its table, `id
-- bigint generated always as identity` in the database): booking is an
-- add, which gives no number and is answered the one the row got. What a
-- database promises of it is only that no parcel had it, so the model
-- makes a different number each way round, and what is proved of a
-- booking is proved for every number it may be given.
--
-- `main` sends the tests' requests to a real PostgreSQL through
-- `Sql.overPostgres` and compares the answers with the model's:
--
--   $ stitchwort run sql-service.sw -- PORT
--
-- and `-- serve PORT HTTP-PORT` is the service itself, listening.
--
-- docs/reviews/postgres-conformance/run.sh starts a throwaway server and
-- runs it; with no port it only says how it is run.
import Std (
  Bool,
  Void,
  Clock,
  Entropy,
  Exists,
  Fail,
  Http,
  IO,
  List,
  Nat,
  Net,
  Option,
  Postgres,
  Result,
  SafeNat,
  Sql,
  Text,
  Throw,
  byDecision
)
import Std.Http (ApiError, Hole, Path, Request, Response, Route, Status)
import Std.Http.Method (Get, Post)
import Std.Sql.Clash (Taken)
import Std.Sql.Kind (TextKind, IntegerKind, BooleanKind)
import Std.Sql.Way (Kept, Reversed)

type Parcel = {
  id: Nat,
  tracking: Text,
  owner: Text,
  grams: Nat,
  courier: Option Nat,
  delivered: Bool
}
type Courier = { id: Nat, name: Text }
-- A parcel is delivered once: its delivery is keyed by the parcel.
type Event = { parcel: Nat, kind: Text }
type Depot = {
  parcels: List Parcel,
  couriers: List Courier,
  events: List Event
}

def Depot.carriedBy: Sql.Link Depot Parcel Courier := {
  table = "parcels",
  column = Sql.field (.courier),
  rows = .parcels,
  target = "couriers",
  key = Sql.field (.id),
  targetRows = .couriers
}

def Depot.eventOf: Sql.Link Depot Event Parcel := {
  table = "events",
  column = Sql.field (.parcel),
  rows = .events,
  target = "parcels",
  key = Sql.field (.id),
  targetRows = .parcels
}

def Couriers.table: Sql.Table Depot Courier := {
  name = "couriers",
  shape = Sql.Shape.of ((id: Nat) (name: Text) => { id, name }) |> .with (.id) |> .with (.name),
  whole = courier => byComputing,
  key = Sql.unique (.id),
  referredBy = [Depot.carriedBy.back],
  rows = .couriers,
  put = depot rows => { depot | couriers = rows },
  stored = depot rows => byComputing
}

def Parcels.table: Sql.Table Depot Parcel := {
  name = "parcels",
  shape = Sql.Shape.of ((id: Nat) (tracking owner: Text) (grams: Nat) (courier: Option Nat) (delivered: Bool) =>
    { id, tracking, owner, grams, courier, delivered })
    |> .with (.id)
    |> .with (.tracking)
    |> .with (.owner)
    |> .with (.grams)
    |> .with (.courier)
    |> .with (.delivered),
  whole = parcel => byComputing,
  key = Sql.unique (.id),
  unique = [Sql.unique (.tracking)],
  references = [Depot.carriedBy.out],
  referredBy = [Depot.eventOf.back],
  made = Some (Sql.column (.id)),
  rows = .parcels,
  put = depot rows => { depot | parcels = rows },
  stored = depot rows => byComputing
}

def Events.table: Sql.Table Depot Event := {
  name = "events",
  shape = Sql.Shape.of ((parcel: Nat) (kind: Text) => { parcel, kind }) |> .with (.parcel) |> .with (.kind),
  whole = event => byComputing,
  key = Sql.unique (.parcel),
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
        { name = "id", kind = IntegerKind, nullable = False, made = True },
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
        { name = "parcel", kind = IntegerKind, nullable = False },
        { name = "kind", kind = TextKind, nullable = False }
      ],
      key = ["parcel"],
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

-- ── The service ──────────────────────────────────────────────────────────

def parcelById (id: Nat): Sql.Query Depot Parcel := Parcels.table.all |> .whereIs (.id) id

def parcelsOf (owner: Text): Sql.Ordered Depot Parcel Parcel :=
  Parcels.table.all |> .whereIs (.owner) owner |> .orderBy (.grams)

def carriedBy (courier: Nat): Sql.Query Depot Parcel := Parcels.table.all |> .whereIs (.courier) (Some courier)

--| The grams each courier carries, by courier, parcels with no courier last.
def gramsByCourier: Sql.Ordered Depot (Sql.Group (Option Nat) Int) (Sql.Group (Option Nat) Int) :=
  Parcels.table.all.groupBy (Sql.the (.courier)) (Sql.the (.grams)).sumOrZero |> .ordered Sql.byKey.ascending

type Top = { owner: Text, tracking: Text, grams: Nat }

--| Whether `other` is counted before `parcel` among their owner's
--| parcels: the heavier first, and the lower number first of two as heavy.
def Parcel.before (other parcel: Parcel): Bool :=
  other.owner == parcel.owner && (parcel.grams < other.grams || (other.grams == parcel.grams && other.id < parcel.id))

-- Each owner's heaviest parcels, as many as asked for. Pipes can't number
-- the rows of each group; a window function does, so this one is SQL text,
-- read against the schema when this file is checked. On a database the
-- text is what runs.
def heaviestText: Sql.Checked Schema.current Nat Top := {
  written = Sql.written "with ranked as (select owner, tracking, grams, row_number() over (partition by owner order by grams desc, id) as place from parcels) select owner, tracking, grams from ranked where place <= $1"
    (Sql.Shape.of ((owner tracking: Text) (grams: Nat) => { owner, tracking, grams })
      |> .column "owner" .owner
      |> .column "tracking" .tracking
      |> .column "grams" .grams),
  fits = byDecision
}

-- What the text means, in the author's words: the model answers with this,
-- and the theorems about `tops` lean on it. Nothing checks it against the
-- text, so `stitchwort audit` lists it as trusted, for `main` and under
-- each theorem that rests on it.
def heaviest: Sql.Meant Schema.current Depot Nat Top := heaviestText.meaning (places way depot =>
  (way.arrange depot.parcels).filter (parcel => (depot.parcels.filter (.before parcel)).length < places)
    |> .map (parcel => { owner = parcel.owner, tracking = parcel.tracking, grams = parcel.grams }))

def deliver (id: Nat): Sql.Write Depot :=
  Parcels.table.set [Sql.to (.delivered) True] ((Sql.is id).on (.id))
    |> .then (Events.table.insert { parcel = id, kind = "delivered" })

@[json]
type Booking = { tracking: Text, owner: Text, grams: SafeNat }

--| The parcel as it is booked, whatever number it is given.
def Booking.parcel (booking: Booking) (id: Nat): Parcel := {
  id,
  tracking = booking.tracking,
  owner = booking.owner,
  grams = booking.grams.toNat,
  courier = None,
  delivered = False
}

def Paths.parcel: Path Nat := Path.from "parcels" |> .hole (Hole.nat "id")

--| The booking as an add: the parcel without its number.
def Booking.add (booking: Booking): Sql.Add Depot := Parcels.table.add booking.parcel

--| One statement, outside any transaction: the clash is the database's
--| answer, and so is the parcel's number.
def book (booking: Booking): {Sql Depot, Fail, Throw ApiError} Response := match booking.add.save with
  | Ok _ => Http.created booking.tracking
  | Err _ => Http.refuse Status.conflict "taken" "a parcel has that tracking code"

--| Reads, decides and writes, as one transaction.
def delivered (id: Nat): {Sql Depot, Fail, Throw ApiError} Response := Sql.transaction (() =>
  match (parcelById id).fetch with
    | [] => Http.refuse Status.notFound "no_such_parcel" "no parcel has that number"
    | [parcel, .._] =>
      match (deliver id).save with
        | Ok _ => Http.ok parcel.tracking
        | Err _ => Http.refuse Status.conflict "already_delivered" "that parcel was delivered before")

--| An owner's parcels, as the handler reads them.
def shown (owner: Text): {Sql Depot, Fail} List Parcel := (parcelsOf owner).fetch

def listed (owner: Text): {Sql Depot, Fail} Response := Http.ok ((shown owner).map .tracking)

def carried (courier: Nat): {Sql Depot, Fail} Response := Http.ok "${(carriedBy courier).fetch.sumBy .grams}"

def totals: {Sql Depot, Fail} Response :=
  Http.ok (gramsByCourier.fetch.map (group => "${(group.key.map .toText).getOr "none"}: ${group.total}"))

def tops: {Sql Depot, Fail} Response :=
  Http.ok ((heaviest.fetch 1).sortOn .owner |> .map (top => "${top.owner}: ${top.tracking}"))

def respond (request: Request): {Throw ApiError, Fail, Sql Depot} Response :=
  Http.Routes.respond
    [
      Route.on Post (Path.from "parcels" |> .body Booking) book,
      Route.on Post (Paths.parcel |> .at "delivery") delivered,
      Route.on Get (Path.from "owners" |> .hole (Hole.text "owner") |> .at "parcels") listed,
      Route.on Get (Path.from "couriers" |> .hole (Hole.nat "id") |> .at "grams") carried,
      Route.fixed Get (Path.from "couriers" |> .at "grams") (() => totals),
      Route.fixed Get (Path.from "owners" |> .at "heaviest") (() => tops)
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
def served (way: Sql.Way) (requests: List Request): (Depot, List (Nat, Text)) := Sql.onModel depot way (() =>
  requests.map (request =>
    let response := Http.answer respond request
    (response.status.code, response.body.toText.getOr "")))

def cy (tracking: Text): Booking := { tracking, owner = "cy", grams = 5 }

def booking (tracking: Text): Request := Http.Test.post "/parcels" (cy tracking)

def deliver2: Request := Http.Test.request Post "/parcels/2/delivery" "".utf8

test "booked, and a code already taken is a 409" :=
  (served Kept [booking "SW4", booking "SW1"]).snd.map .fst == [201, 409]
    ∧ (served Reversed [booking "SW4", booking "SW1"]).snd.map .fst == [201, 409]

test "what a booking sends: the parcel without its number, which the database answers" :=
  (cy "SW4").add.steps.map (.statement.text)
    == ["insert into \"parcels\" (\"tracking\", \"owner\", \"grams\", \"courier\", \"delivered\") values ($1, $2, $3, $4, $5) on conflict do nothing returning \"id\""]

test "booked on the model: the parcel has the number answered, whichever it is" :=
  let check := (gap: Nat) =>
    match (cy "SW4").add.run gap depot with
      | Err _ => False
      | Ok (number, after) =>
        after.parcels.any (p => p.id == number && p.tracking == "SW4") && !(depot.parcels.any (p => p.id == number))
  check 0 ∧ check 1

test "the two ways round make different numbers: a test that names one passes only one way" :=
  ((cy "SW4").add.run Kept.gap depot).map (.fst) != ((cy "SW4").add.run Reversed.gap depot).map (.fst)

test "a code in use: refused, whichever number would have been made" :=
  (cy "SW1").add.run 0 depot == Err (Taken "parcels") ∧ (cy "SW1").add.run 1 depot == Err (Taken "parcels")

test "delivered once with its event, then a 409, and a 404 for no parcel" :=
  let (after, answers) := served Kept [deliver2, deliver2, Http.Test.request Post "/parcels/9/delivery" "".utf8]
  answers.map .fst == [200, 409, 404]
    ∧ after.events.map .parcel == [2]
    ∧ (after.parcels.filter .delivered).map .id == [2]

test "an owner's parcels, lightest first, whichever way the database answers" :=
  (served Kept [Http.Test.get "/owners/ada/parcels"]).snd == [(200, "[\"SW2\",\"SW1\"]")]
    ∧ (served Reversed [Http.Test.get "/owners/ada/parcels"]).snd == [(200, "[\"SW2\",\"SW1\"]")]

test "a courier's grams" := (served Reversed [Http.Test.get "/couriers/7/grams"]).snd == [(200, "\"1700\"")]

test "a total for each courier" :=
  (served Kept [Http.Test.get "/couriers/grams"]).snd == [(200, "[\"7: 1700\",\"none: 20\"]")]

test "each owner's heaviest parcel, from SQL text: the model answers with the meaning beside it" :=
  (served Kept [Http.Test.get "/owners/heaviest"]).snd == [(200, "[\"ada: SW1\",\"bob: SW3\"]")]
    ∧ (served Reversed [Http.Test.get "/owners/heaviest"]).snd == [(200, "[\"ada: SW1\",\"bob: SW3\"]")]

test "the same text with no meaning given can't be answered by the model, and says so" :=
  (Sql.onModel depot Kept (() => Fail.toResult (() => heaviestText.fetch 1))).snd
    == Err (Sql.Checked.unmeant heaviestText.written.text)

test "an unordered answer changes with the order, so a test that leans on it is found out" :=
  (Sql.onModel depot Kept (() => Fail.toResult (() => (carriedBy 7).fetch.map .id))).snd == Ok [1, 3]
    ∧ (Sql.onModel depot Reversed (() => Fail.toResult (() => (carriedBy 7).fetch.map .id))).snd == Ok [3, 1]

test "what a delivery sends" :=
  (Sql.onModel depot Kept (() => Sql.recording (() => Http.answer respond deliver2))).snd.fst
    == ["begin",
      "select \"id\", \"tracking\", \"owner\", \"grams\", \"courier\", \"delivered\" from \"parcels\" where \"id\" = $1",
      "update \"parcels\" set \"delivered\" = $1 where \"id\" = $2",
      "select 1 from \"events\" where \"parcel\" = $1 limit $2", "select 1 from \"parcels\" where \"id\" = $1",
      "insert into \"events\" (\"parcel\", \"kind\") values ($1, $2) on conflict do nothing returning \"parcel\"",
      "commit"]

-- ── What the author is sure of ───────────────────────────────────────────

--| Only this owner's parcels are ever answered: whatever the depot holds
--| and whichever way the database orders its answer.
theorem shownAreTheirs ∀ (owner: Text) (depot: Depot) (way: Sql.Way) (answer: List Parcel)
    (answered: (Sql.onModel depot way (() => Fail.toResult (() => shown owner))).snd = Ok answer) (parcel: Parcel)
    (given: parcel ∈ answer):
    parcel.owner = owner :=
  let allowed := Sql.Ordered.fetchAllowed (parcelsOf owner) way depot
  let inQuery :=
    Sql.Ordered.allowedRows
      (parcelsOf owner)
      depot
      answer
      (r => byComputing)
      (rewrite <- Result.okInjective answered then allowed)
      parcel
      given
  Sql.isSound
    (.owner)
    owner
    parcel
    (Sql.Query.whereSound Parcels.table.all ((Sql.is owner).on (.owner)) depot parcel inQuery).right

--| A list with something in it isn't shorter than one.
theorem noneBefore ∀ (xs: List a) (x: a) (member: x ∈ xs) (short: xs.length < 1): Void := match xs with
  | [_, .._] => Bool.falseNotTrue short

--| The parcel answered as an owner's heaviest is as heavy as any parcel of
--| theirs, whatever the depot holds and whichever way the database orders
--| its answer. This is about the meaning given beside the SQL text: on a
--| database it holds as far as the text means what `heaviest` says.
--|
--| The proof: the answer is the meaning's (`Sql.Meant.fetchOnModel`), so
--| the row comes from a parcel that nothing is counted before; a heavier
--| parcel of the same owner would be counted before it.
theorem topIsHeaviest ∀ (depot: Depot) (way: Sql.Way) (answer: List Top)
    (answered: (Sql.onModel depot way (() => Fail.toResult (() => heaviest.fetch 1))).snd = Ok answer) (top: Top)
    (given: top ∈ answer) (parcel: Parcel)
    (theirs: parcel ∈ depot.parcels)
    (same: parcel.owner = top.owner):
    parcel.grams ≤ top.grams :=
  let meant: Ok (heaviest.means 1 way depot) = Ok answer := answered
  let inMeaning: top ∈ heaviest.means 1 way depot := rewrite Result.okInjective meant then given
  let Witness first (Both kept made) := List.memMapElim _ top _ inMeaning
  let (Both _ alone) := List.memFilter _ _ kept
  let theirOwner: parcel.owner = first.owner := rewrite <- made at same then same
  rewrite <- made then
    Nat.leOfNotLt first.grams parcel.grams (heavier =>
      let counted: parcel.before first = True :=
        rewrite repeatedly [Text.beqOfEq parcel.owner first.owner theirOwner, heavier]
      noneBefore (depot.parcels.filter (.before first)) parcel (List.memFilterIntro _ _ theirs counted) alone)

--| Every delivered parcel has its event. No constraint in a database can
--| say this: it is kept only if every write keeps it.
def Depot.Recorded (depot: Depot): Prop :=
  ∀ (p ∈ depot.parcels) => p.delivered = True → ∃ (e ∈ depot.events) => e.parcel = p.id

--| The write keeps it (as in examples/accept/sql-parcels.sw).
theorem deliverRecorded ∀ (depot after: Depot) (id: Nat) (before: depot.Recorded)
    (done: (deliver id).apply depot = Ok after):
    after.Recorded :=
  (rewrite (deliver id).savedIs depot after done then
    (p member wasDelivered =>
      match List.memMapIf _ _ _ p member with
        | (old, _, Inl (isIt, same)) => (_, Inl byComputing, rewrite same then (Sql.isSound (.id) id old isIt).flipped)
        | (old, wasThere, Inr (_, same)) =>
          match before old wasThere (rewrite <- same then wasDelivered) with
            | (e, eMember, eIsIts) => (e, Inr eMember, rewrite same then eIsIts)))

--| The depot the delivery handler leaves, whatever it answered.
def afterDelivery (depot: Depot) (way: Sql.Way) (id: Nat): Depot :=
  (Sql.onModel depot way (() => Fail.toResult (() => Throw.toResult (() => delivered id)))).fst

--| The whole handler keeps it, with its refusals: answered 200, 404 or
--| 409, every delivered parcel still has its event. Proof idea: open the
--| transaction with the library's lemma (`Sql.Closed.aroundIs`), then
--| split on what the read found and on whether the write was saved; a
--| refusal leaves the depot it began with.
theorem deliveredKeepsRecorded ∀ (depot: Depot) (way: Sql.Way) (id: Nat) (before: depot.Recorded):
    (afterDelivery depot way id).Recorded :=
  match Sql.Closed.aroundIs with
    | Witness closed same =>
      rewrite same then
        match found: way.arrange ((parcelById id).rows depot) with
          | [] => before
          | [parcel, ..rest] =>
            match saved: (deliver id).apply depot with
              | Ok after => deliverRecorded depot after id before saved
              | Err clash => before

-- ── The whole service ────────────────────────────────────────────────────

--| The model's own answer to a booking is one a database may give, so
--| what is proved of every allowed outcome is true of the tests above.
theorem bookRunsAllowed ∀ (booking: Booking) (gap: Nat) (depot: Depot):
    booking.add.Allows depot (booking.add.run gap depot) :=
  booking.add.runAllowed gap depot

--| The number a booking is answered is no earlier parcel's, whatever the
--| database chose.
theorem bookedIsNew ∀ (depot after: Depot) (booking: Booking) (number: Nat)
    (booked: booking.add.Allows depot (Ok (number, after))) (earlier: Parcel)
    (there: earlier ∈ depot.parcels):
    earlier.id ≠ number :=
  (Parcels.table.makes (.id)).insertNew booking.parcel depot after number booked earlier there

--| A booking keeps the rule, whichever number the database makes: the
--| new parcel isn't delivered.
theorem bookRecorded ∀ (depot after: Depot) (booking: Booking) (number: Nat)
    (before: depot.Recorded) (booked: booking.add.Allows depot (Ok (number, after))):
    after.Recorded :=
  (rewrite booking.add.savedIs depot number after booked then
    (p member wasDelivered =>
      match member with
        | Inl isNew => Void.impossible (Bool.falseNotTrue (rewrite <- isNew at wasDelivered then wasDelivered))
        | Inr old => before p old wasDelivered))

--| Whatever is asked of the service, every delivered parcel still has its
--| event: each route's handler keeps the rule, and so do the library's
--| 404 and 405 and a body that doesn't read. Proof idea: the law of whole
--| services (`Http.Routes.everyRespond`), one proof for each route.
theorem everyRequestKeepsRecorded ∀ (depot: Depot) (way: Sql.Way) (request: Request) (before: depot.Recorded):
    ((Sql.onModel depot way (() =>
      Fail.toResult (() =>
        Throw.toResult (() =>
          Http.Routes.respondUnchecked
            [
              Route.on Post (Path.from "parcels" |> .body Booking) book,
              Route.on Post (Paths.parcel |> .at "delivery") delivered,
              Route.on Get (Path.from "owners" |> .hole (Hole.text "owner") |> .at "parcels") listed,
              Route.on Get (Path.from "couriers" |> .hole (Hole.nat "id") |> .at "grams") carried,
              Route.fixed Get (Path.from "couriers" |> .at "grams") (() => totals),
              Route.fixed Get (Path.from "owners" |> .at "heaviest") (() => tops)
            ]
            request)))).fst).Recorded :=
  Http.Routes.everyRespond
    [
      Route.on Post (Path.from "parcels" |> .body Booking) book,
      Route.on Post (Paths.parcel |> .at "delivery") delivered,
      Route.on Get (Path.from "owners" |> .hole (Hole.text "owner") |> .at "parcels") listed,
      Route.on Get (Path.from "couriers" |> .hole (Hole.nat "id") |> .at "grams") carried,
      Route.fixed Get (Path.from "couriers" |> .at "grams") (() => totals),
      Route.fixed Get (Path.from "owners" |> .at "heaviest") (() => tops)
    ]
    request
    (run => ((Sql.onModel depot way (() => Fail.toResult (() => Throw.toResult run))).fst).Recorded)
    before
    (allowed => before)
    (
      Http.Route.onKeeps _ _ _ _ _
        (booking =>
          match ran: booking.add.run way.gap depot with
            | Ok (number, after) =>
              let allowed := booking.add.runAllowed way.gap depot
              bookRecorded depot after booking number before (rewrite ran at allowed then allowed)
            | Err clash => before)
        (error refused => before),
      Http.Route.onKeeps _ _ _ _ _
        (id =>
          match Sql.Closed.aroundIs with
            | Witness closed same =>
              rewrite same then
                match found: way.arrange ((parcelById id).rows depot) with
                  | [] => before
                  | [parcel, ..rest] =>
                    match saved: (deliver id).apply depot with
                      | Ok after => deliverRecorded depot after id before saved
                      | Err clash => before)
        (error refused => before),
      Http.Route.onKeeps _ _ _ _ _ (owner => before) (error refused => before),
      Http.Route.onKeeps _ _ _ _ _ (id => before) (error refused => before),
      Http.Route.fixedKeeps _ _ _ _ _ before,
      Http.Route.fixedKeeps _ _ _ _ _ before,
      ()
    )

-- ── A storage ability of the service's own, over the database ────────────

--| What one part of the service may ask of its storage, in its own words.
ability Store where
  find: Nat → {Store} Option Parcel
  add: (Nat → Parcel) → {Store} Result Nat Sql.Clash

--| The storage as queries and writes on the depot.
def Store.inDepot (prog: () → {Store, Sql Depot, Fail | e} a): {Sql Depot, Fail | e} a :=
  handle prog() with
    | return result => result
    | Store.find id, resume => resume (parcelById id).fetch.head
    | Store.add make, resume => resume (Parcels.table.add make).save

def ownerOf (id: Nat): {Store} Option Text := (Store.find id).map .owner

test "the service's own storage, answered through the database's model" :=
  (Sql.onModel depot Reversed (() => Fail.toResult (() => Store.inDepot (() => ownerOf 3)))).snd == Ok (Some "bob")

--| What `Store.find` means, through both handlers, by computing.
theorem findMeans ∀ (depot: Depot) (way: Sql.Way) (id: Nat):
    (Sql.onModel depot way (() => Fail.toResult (() => Store.inDepot (() => Store.find id)))).snd
      = Ok (way.arrange ((parcelById id).rows depot)).head :=
  byComputing

-- ── The same service on a real PostgreSQL ────────────────────────────────

def tables: List Postgres.Query :=
  ["drop table if exists events, parcels, couriers",
        "create table couriers (id bigint primary key, name text not null)",
        "create table parcels (id bigint generated always as identity primary key, tracking text not null unique, owner text not null, grams bigint not null, courier bigint references couriers (id), delivered boolean not null)",
        "create table events (parcel bigint primary key references parcels (id), kind text not null)"].map
      Postgres.Query.plain

--| What the trial sends: every route, its refusals among them.
def trial: List Request := [
  booking "SW4",
  booking "SW1",
  deliver2,
  deliver2,
  Http.Test.request Post "/parcels/9/delivery" "".utf8,
  Http.Test.get "/owners/ada/parcels",
  Http.Test.get "/couriers/7/grams",
  Http.Test.get "/couriers/grams",
  Http.Test.get "/owners/heaviest"
]

--| Fills the tables with `depot`'s rows, then answers the trial's requests.
--| The parcels are added in the order of their numbers, to tables just
--| made, so the database numbers them as `depot` does.
def onDatabase (): {Sql Depot, Net, Clock, Fail} List (Nat, Text) :=
  let _ := depot.couriers.map (courier => (Couriers.table.insert courier).save)
  let _ := depot.parcels.map (parcel => (Parcels.table.add (id => { parcel | id })).save)
  trial.map (request =>
    let response := Http.answer respond request
    (response.status.code, response.body.toText.getOr ""))

def onServer (port: Nat): {Net, Clock, Entropy, IO} () :=
  let settings: Postgres.Settings := { address = { host = "127.0.0.1", port }, user = "desk", database = "desk" }
  match Postgres.connect settings with
    | Err failure => IO.print "can't connect: ${failure.describe}"
    | Ok connection =>
      let (made, ready) := connection.run tables
      let _ := ready.close
      match made, Fail.toResult (() => Sql.overPostgres settings Schema.current onDatabase) with
        | Err failure, _ => IO.print "the tables weren't made: ${failure.describe}"
        | _, Err why => IO.print "the database: ${why}"
        | _, Ok answers =>
          answers.forEach (answer => IO.print "${answer.fst} ${answer.snd}")
          IO.print "the model's answers are the same: ${answers == (served Kept trial).snd}"

--| What the check of the database noted when the service connected,
--| printed before the first request is taken.
def noted (notes: List Text): {IO} () := notes.forEach (note => IO.print "the database: ${note}")

--| The service itself: the real network, one connection to the database
--| for the service's life, and every request answered through it. The
--| handler connects, so it stands round the serving: plain `Http.serve`
--| brings a network that only listens. Every connection is compared with
--| `Schema.current` first; a database that differs stops the service at
--| the start, and fails a request when it is found on connecting again.
def serve (settings: Postgres.Settings) (port: Nat): {IO, Fail, Partial} () := Net.real (() =>
  Entropy.system (() =>
    Clock.real (() =>
      Sql.overPostgres settings Schema.current (notes := noted) (() =>
        Http.serveWith (port := port) (request => respond request)))))

def main (): {IO, Fail, Partial} () := match IO.args () with
  | ["serve", database, port] =>
    serve
      { address = { host = "127.0.0.1", port = database.toNat.getOr 5432 }, user = "desk", database = "desk" }
      (port.toNat.getOr 8080)
  | [port] if port.toNat.isSome =>
    Net.real (() => Entropy.system (() => Clock.real (() => onServer (port.toNat.getOr 0))))
  | _ =>
    IO.print
        "usage: stitchwort run sql-service.sw -- PORT, for the trial on a PostgreSQL on 127.0.0.1, or -- serve PORT HTTP-PORT"
