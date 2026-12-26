-- Chapter 14: the workshop after its second migration, which adds the
-- mechanics. A unique column, a column that may be null, joins, and a total
-- for each group. Only what is new is here, with the tables it needs: in
-- the service itself these stand beside the routes of `workshop.sw`.
import Std (
  Clock,
  Date,
  Entropy,
  Env,
  Fail,
  Http,
  IO,
  Instant,
  Int,
  Json,
  List,
  Nat,
  Net,
  Option,
  Postgres,
  Result,
  Sql,
  Text,
  Throw,
  byDecision
)
import Std.Http (ApiError, Hole, Path, Request, Response, Route, Status)
import Std.Http.Method (Get, Post)
import Std.Sql.Clash (NoSuchRow, Taken)
import Std.Sql.Kind (TextKind, IntegerKind, BooleanKind, InstantKind)
import Std.Sql.Way (Kept, Reversed)

-- begin records
--| Someone who mends bicycles. No two have the same name.
@[sql]
type Mechanic = { id: Nat, name: Text }

--| A bicycle left for repair. `mechanic`, and when the job was `taken` on,
--| are `None` until somebody takes it on.
@[sql]
type Job = {
  id: Nat,
  bike: Text,
  owner: Text,
  done: Bool,
  mechanic: Option Nat,
  taken: Option Instant
}

--| What a finished job cost, in pence.
@[sql]
type Charge = { job: Nat, pence: Nat }

type Shop = { mechanics: List Mechanic, jobs: List Job, charges: List Charge }
-- end records

def Shop.chargeOf: Sql.Link Shop Charge Job := Sql.link .charges .job (to := .jobs) (key := .id)

-- begin tables
--| A job may have a mechanic: `jobs.mechanic` refers to `mechanics.id`.
def Shop.mechanicOf: Sql.Link Shop Job Mechanic := Sql.link .jobs .mechanic (to := .mechanics) (key := .id)

def Mechanics.table: Sql.Table Shop Mechanic :=
  Sql.table .mechanics (key := .id) |> .withMade .id |> .withUnique .name |> .referredToBy Shop.mechanicOf

def Jobs.table: Sql.Table Shop Job :=
  Sql.table .jobs (key := .id) |> .withMade .id |> .refersBy Shop.mechanicOf |> .referredToBy Shop.chargeOf
-- end tables

def Charges.table: Sql.Table Shop Charge := Sql.table .charges (key := .job) |> .refersBy Shop.chargeOf

--| Written by `Sql.Migrate` from both migrations: see "A second migration".
def Schema.current: Sql.Schema := {
  tables = [
    {
      name = "charges",
      columns = [
        { name = "job", kind = IntegerKind, nullable = False },
        { name = "pence", kind = IntegerKind, nullable = False }
      ],
      key = ["job"],
      unique = [],
      references = [{ column = "job", target = "jobs", key = "id" }],
      checks = []
    },
    {
      name = "jobs",
      columns = [
        { name = "id", kind = IntegerKind, nullable = False, made = True },
        { name = "bike", kind = TextKind, nullable = False },
        { name = "owner", kind = TextKind, nullable = False },
        { name = "done", kind = BooleanKind, nullable = False },
        { name = "mechanic", kind = IntegerKind, nullable = True },
        { name = "taken", kind = InstantKind, nullable = True }
      ],
      key = ["id"],
      unique = [],
      references = [{ column = "mechanic", target = "mechanics", key = "id" }],
      checks = []
    },
    {
      name = "mechanics",
      columns = [
        { name = "id", kind = IntegerKind, nullable = False, made = True },
        { name = "name", kind = TextKind, nullable = False }
      ],
      key = ["id"],
      unique = [["name"]],
      references = [],
      checks = []
    }
  ],
  migrations = [
    {
      number = 1,
      file = "0001_workshop.sql",
      hash = "874f3f16e971a680854b9a4bd2ff013512a0cf70b192cc806c75b753114f1fa8"
    },
    {
      number = 2,
      file = "0002_mechanics.sql",
      hash = "2de2d78a4e85516cda809a2b951d9fee86c4770f6b93f081bc929814ccc48f0d"
    }
  ]
}

--| The service's tables, for `main` to give to `Sql.overPostgres`, which
--| compares them with the schema once more when the service starts.
def Tables.all: List Sql.Described := [Mechanics.table.described, Jobs.table.described, Charges.table.described]

theorem tablesFit: Schema.current.faults Tables.all = [] := byDecision

-- begin waiting
--| The unfinished jobs nobody has taken on, the oldest first.
def waiting: Sql.Ordered Shop Job Job :=
  Jobs.table.all |> .whereIs .done False |> .where .mechanic Sql.isNull |> .orderBy .id

--| How many jobs were taken on each day. A day is UTC's.
def takenPerDay: Sql.Ordered Shop (Sql.Group (Option Date) Nat) (Sql.Group (Option Date) Nat) :=
  Jobs.table.all |> .where .taken Sql.notNull |> .groupBy (Sql.dayOf .taken) Sql.count |> .ordered Sql.byKey.ascending

--| How many jobs were taken on in each month, a month being its first day.
def takenPerMonth: Sql.Ordered Shop (Sql.Group (Option Date) Nat) (Sql.Group (Option Date) Nat) :=
  Jobs.table.all |> .where .taken Sql.notNull |> .groupBy (Sql.monthOf .taken) Sql.count |> .ordered Sql.byKey.ascending
-- end waiting

def jobsFor (mechanic: Nat): Sql.Query Shop Job := Jobs.table.all |> .whereIs .mechanic (Some mechanic)

-- begin joins
@[json]
type Assigned = { bike: Text, mechanic: Text, taken: Option Instant }

--| Each job somebody has taken on, with the mechanic's name and when.
def assigned: Sql.Ordered Shop (Sql.Joined Job Mechanic) Assigned :=
  Jobs.table.all.join Mechanics.table.all Shop.mechanicOf.toTarget
    |> .ordered (Sql.ofLeft .id).ascending
    |> .select
      (Sql.Choice.of (bike mechanic taken => { bike, mechanic, taken })
        |> .with (Sql.ofLeft .bike)
        |> .with (Sql.ofRight .name)
        |> .with (Sql.ofLeft .taken))
-- end joins

-- begin free
--| The mechanics with no unfinished job.
def free: Sql.Query Shop Mechanic :=
  Mechanics.table.all |> .whereNone (Jobs.table.all |> .whereIs .done False) Shop.mechanicOf.fromTarget

--| The mechanics who have ever had a job of this owner's, each once.
def knownTo (owner: Text): Sql.Query Shop Mechanic :=
  Mechanics.table.all |> .whereAny (Jobs.table.all |> .whereIs .owner owner) Shop.mechanicOf.fromTarget
-- end free

-- begin groups
--| What each owner has paid in all, in pence, the most first.
def spent: Sql.Ordered Shop (Sql.Group Text Int) (Sql.Group Text Int) :=
  Charges.table.all.join Jobs.table.all Shop.chargeOf.toTarget
    |> .groupBy (Sql.ofRight .owner) (Sql.ofLeft .pence).sumOrZero
    |> .ordered Sql.byTotal.descending
    |> .thenBy Sql.byKey.byCodePoint.ascending
-- end groups

-- begin report
type Custom = { jobs: Nat, taken: Nat, last: Option Instant }

--| How many jobs there are, how many of them somebody took on, and when the
--| last of those was.
def custom: Sql.Total Job Custom :=
  Sql.Totals.of (jobs taken last => { jobs, taken, last })
    |> .with .jobs Sql.count
    |> .with .taken (Sql.the .taken).counted
    |> .with .last (Sql.the .taken).greatest
    |> .total

--| The owners who have brought two jobs or more, the most first.
def regulars: Sql.Ordered Shop (Sql.Group Text Custom) (Sql.Group Text Custom) :=
  Jobs.table.all
    |> .groupBy (Sql.the .owner) custom
    |> .having .total.jobs (Sql.atLeast 2)
    |> .ordered (Sql.descending .total.jobs)
    |> .thenBy Sql.byKey.byCodePoint.ascending

--| Each owner's newest job.
def newest: Sql.Query Shop Job := Jobs.table.all |> .firstOfEach (Sql.the .owner) [Sql.descending .id]
-- end report

-- begin handlers
@[json]
type Hire = { name: Text }

--| Takes a mechanic on. The database refuses a name somebody has.
def hired (hire: Hire): {Sql Shop, Fail, Throw ApiError} Response :=
  match (Mechanics.table.add (id => { id, name = hire.name })).save with
    | Ok id => Http.created [codec := Json.digits] id
    | Err (Taken _) => Http.refuse Status.conflict "name_taken" "there is a mechanic of that name"
    | Err _ => Http.refuse Status.conflict "not_hired" "the mechanic could not be added"

--| Gives a job to a mechanic, now: 404 for no such job, 409 for no such mechanic.
def given (job mechanic: Nat): {Clock, Sql Shop, Fail, Throw ApiError} Response :=
  let take := [Sql.to .mechanic (Some mechanic), Sql.to .taken (Some (Clock.now ()))]
  match (Jobs.table.setExisting take .id (Sql.is job)).save with
    | Ok _ => Http.noContent
    | Err (NoSuchRow _) => Http.refuse Status.notFound "no_such_job" "no job has that number"
    | Err _ => Http.refuse Status.conflict "no_such_mechanic" "no mechanic has that number"
-- end handlers

-- begin next
--| Gives a mechanic the job that has waited longest: 404 if none waits.
def takenNext (mechanic: Nat): {Clock, Sql Shop, Fail, Throw ApiError} Response :=
  let take := [Sql.to .mechanic (Some mechanic), Sql.to .taken (Some (Clock.now ()))]
  Sql.transaction (busy := Http.busy) (() =>
    match (waiting.limit 1).fetch with
      | [] => Http.refuse Status.notFound "nothing_waiting" "no job is waiting"
      | [job, .._] =>
        match (Jobs.table.set take .id (Sql.is job.id)).save with
          | Ok _ => Http.ok job.bike
          | Err _ => Http.refuse Status.conflict "no_such_mechanic" "no mechanic has that number")
-- end next

def respond (request: Request): {Throw ApiError, Fail, Clock, Sql Shop} Response :=
  Http.Routes.respond
    [
      Route.on Post (Path.from "mechanics" |> .body Hire) hired,
      Route.on Post
        (Path.from "jobs" |> .hole (Hole.nat "job") |> .at "mechanic" |> .hole (Hole.nat "mechanic"))
        ((job, mechanic) => given job mechanic),
      Route.on Post (Path.from "mechanics" |> .hole (Hole.nat "mechanic") |> .at "next") takenNext,
      Route.fixed Get (Path.from "jobs" |> .at "waiting") (() => Http.ok (waiting.fetch.map .bike)),
      Route.fixed Get (Path.from "jobs" |> .at "assigned") (() => Http.ok assigned.fetch),
      Route.fixed Get (Path.from "jobs" |> .at "days") (() =>
        Http.ok (takenPerDay.fetch.map (group => "${group.key.fold "" .text}: ${group.total}"))),
      Route.fixed Get (Path.from "owners" |> .at "spent") (() =>
        Http.ok (spent.fetch.map (group => "${group.key}: ${group.total}")))
    ]
    request

-- begin tests
def morning: Instant := Instant.at (Date.of 2026 12 23) 9 30 0
def lateThatDay: Instant := Instant.at (Date.of 2026 12 23) 23 59 59
def nextMorning: Instant := Instant.at (Date.of 2026 12 24) 8 0 0

def shop: Shop := {
  mechanics = [{ id = 1, name = "mo" }, { id = 2, name = "sam" }],
  jobs = [
    { id = 1, bike = "red tourer", owner = "ada", done = True, mechanic = Some 2, taken = Some morning },
    { id = 2, bike = "tandem", owner = "ada", done = True, mechanic = Some 1, taken = Some lateThatDay },
    { id = 3, bike = "blue folder", owner = "bob", done = True, mechanic = Some 2, taken = Some nextMorning },
    { id = 4, bike = "trike", owner = "cy", done = False, mechanic = None, taken = None }
  ],
  charges = [{ job = 1, pence = 2500 }, { job = 2, pence = 4000 }, { job = 3, pence = 900 }]
}

test "a job nobody has taken on is waiting, and in no line of the join" :=
  waiting.run shop |> .map .bike == ["trike"]
    ∧ assigned.run shop |> .map .bike == ["red tourer", "tandem", "blue folder"]

test "jobs taken on each day, a second before midnight being the day before" :=
  takenPerDay.run shop
    == [{ key = Some (Date.of 2026 12 23), total = 2 }, { key = Some (Date.of 2026 12 24), total = 1 }]

test "jobs taken on each month" := takenPerMonth.run shop == [{ key = Some (Date.of 2026 12 1), total = 3 }]

test "mechanics with nothing to do, and those who have had an owner's job" :=
  let reopened := (Jobs.table.set [Sql.to .done False] .id (Sql.is 2)).leaves shop
  free.run reopened |> .map .name == ["sam"]
    ∧ (knownTo "ada").run shop |> .map .name == ["mo", "sam"]
    ∧ (knownTo "bob").run shop |> .map .name == ["sam"]

test "each owner's total; cy, with no charge, has no group" :=
  spent.run shop == [{ key = "ada", total = 6500 }, { key = "bob", total = 900 }]
-- end tests

test "owners with two jobs or more, and each owner's newest" :=
  regulars.run shop == [{ key = "ada", total = { jobs = 2, taken = 2, last = Some lateThatDay } }]
    ∧ (newest.run shop).sortOn .id |> .map .bike == ["tandem", "blue folder", "trike"]

test "a mechanic's jobs" := (jobsFor 2).run shop |> .map .id == [1, 3]

--| Each answer's status and body, all the requests coming at `nextMorning`.
def answers (way: Sql.Way) (requests: List Request): List (Nat, Text) :=
  (Sql.onModel shop way (() =>
    Clock.fixed nextMorning (() =>
      requests.map (request =>
        let response := Http.answer respond request
        (response.status.code, response.body.toText.getOr ""))))).snd

def statuses (way: Sql.Way) (requests: List Request): List Nat := (answers way requests).map .fst

test "a job given to a mechanic says when, in the JSON" :=
  ((answers Kept [Http.Test.postText "/jobs/4/mechanic/1" "", Http.Test.get "/jobs/assigned"]).map .snd).any
    (.contains "{\"bike\":\"trike\",\"mechanic\":\"mo\",\"taken\":\"2026-12-24T08:00:00Z\"}")

-- begin statuses
test "a name that is taken is a 409, whichever way the database answers" :=
  let hire := Http.Test.post "/mechanics" ({ name = "kit" }: Hire)
  statuses Kept [hire, hire] == [201, 409] ∧ statuses Reversed [hire, hire] == [201, 409]
-- end statuses

test "a job given to a mechanic, to nobody there, and no job" :=
  statuses Kept [
    Http.Test.postText "/jobs/4/mechanic/1" "",
    Http.Test.postText "/jobs/4/mechanic/9" "",
    Http.Test.postText "/jobs/9/mechanic/1" ""
  ]
    == [204, 409, 404]

-- begin at-once
--| What the service does for one request, all of them coming at `nextMorning`.
def served (request: Request): () → {Sql Shop} Nat := () =>
  Clock.fixed nextMorning (() => (Http.answer respond request).status.code)

test "two mechanics ask for the one waiting job at once: one gets it" :=
  let asks := [Http.Test.postText "/mechanics/1/next" "", Http.Test.postText "/mechanics/2/next" ""]
  (Sql.everyOrder served shop asks).all (after => (after.answered.map .answer).sort == [200, 404])
-- end at-once

def main (): {IO, Fail, Partial} () := Net.real (() =>
  Entropy.system (() =>
    Clock.real (() =>
      Env.real (() =>
        Sql.overPostgres (Postgres.Settings.fromEnv "WORKSHOP_DB") Schema.current (tables := Tables.all) (() =>
          Http.serveWith (port := 8080) (request => respond request))))))
