-- Chapter 14: the workshop after its second migration, which adds the
-- mechanics. A unique column, a column that may be null, joins, and a total
-- for each group. Only what is new is here, with the tables it needs: in
-- the service itself these stand beside the routes of `workshop.sw`.
import Std (
  Clock,
  Entropy,
  Env,
  Fail,
  Http,
  IO,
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
import Std.Sql.Kind (TextKind, IntegerKind, BooleanKind)
import Std.Sql.Way (Kept, Reversed)

-- begin records
--| Someone who mends bicycles. No two have the same name.
type Mechanic = { id: Nat, name: Text }

--| A bicycle left for repair. `mechanic` is `None` until somebody takes it on.
type Job = {
  id: Nat,
  bike: Text,
  owner: Text,
  done: Bool,
  mechanic: Option Nat
}

--| What a finished job cost, in pence.
type Charge = { job: Nat, pence: Nat }

type Shop = { mechanics: List Mechanic, jobs: List Job, charges: List Charge }
-- end records

-- begin tables
def Shop.chargeOf: Sql.Link Shop Charge Job := Sql.link "charges" (.charges) (.job) "jobs" (.jobs) (.id)

--| A job may have a mechanic: `jobs.mechanic` refers to `mechanics.id`.
def Shop.mechanicOf: Sql.Link Shop Job Mechanic := Sql.link "jobs" (.jobs) (.mechanic) "mechanics" (.mechanics) (.id)

def Mechanics.table: Sql.Table Shop Mechanic :=
  Sql.table "mechanics"
    (.mechanics)
    (Sql.Shape.of (id name => { id, name }) |> .with (.id) |> .with (.name))
    (whole := mechanic => byComputing)
    (key := (.id))
    |> .withMade (.id)
    |> .withUnique (.name)
    |> .withReferrer Shop.mechanicOf

def Jobs.table: Sql.Table Shop Job :=
  Sql.table "jobs"
    (.jobs)
    (Sql.Shape.of (id bike owner done mechanic => { id, bike, owner, done, mechanic })
      |> .with (.id)
      |> .with (.bike)
      |> .with (.owner)
      |> .with (.done)
      |> .with (.mechanic))
    (whole := job => byComputing)
    (key := (.id))
    |> .withMade (.id)
    |> .withReference Shop.mechanicOf
    |> .withReferrer Shop.chargeOf
-- end tables

def Charges.table: Sql.Table Shop Charge :=
  Sql.table "charges"
    (.charges)
    (Sql.Shape.of (job pence => { job, pence }) |> .with (.job) |> .with (.pence))
    (whole := charge => byComputing)
    (key := (.job))
    |> .withReference Shop.chargeOf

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
        { name = "mechanic", kind = IntegerKind, nullable = True }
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
      hash = "a8e24a85be1f1ce6448519a79d3f3d710c151b78235b8d96877b46c25ffd7d05"
    }
  ]
}

theorem mechanicsFit: Mechanics.table.faults Schema.current = [] := byDecision
theorem jobsFit: Jobs.table.faults Schema.current = [] := byDecision
theorem chargesFit: Charges.table.faults Schema.current = [] := byDecision

--| The service's tables, for `main` to give to `Sql.overPostgres`, which
--| compares them with the schema once more when the service starts.
def Tables.all: List Sql.Described := [Mechanics.table.described, Jobs.table.described, Charges.table.described]

-- begin waiting
--| The unfinished jobs nobody has taken on, the oldest first.
def waiting: Sql.Ordered Shop Job Job :=
  Jobs.table.all |> .whereIs (.done) False |> .where (.mechanic) Sql.isNull |> .orderBy (.id)

def jobsFor (mechanic: Nat): Sql.Query Shop Job := Jobs.table.all |> .whereIs (.mechanic) (Some mechanic)
-- end waiting

-- begin joins
type Assigned = { bike: Text, mechanic: Text }

--| Each job somebody has taken on, with the mechanic's name.
def assigned: Sql.Ordered Shop (Sql.Joined Job Mechanic) Assigned :=
  Jobs.table.all.join Mechanics.table.all Shop.mechanicOf.toTarget
    |> .ordered (Sql.ofLeft (.id)).ascending
    |> .select
      (Sql.Choice.of (bike mechanic => { bike, mechanic }) |> .with (Sql.ofLeft (.bike)) |> .with (Sql.ofRight (.name)))
-- end joins

-- begin groups
--| What each owner has paid in all, in pence, the most first.
def spent: Sql.Ordered Shop (Sql.Group Text Int) (Sql.Group Text Int) :=
  Charges.table.all.join Jobs.table.all Shop.chargeOf.toTarget
    |> .groupBy (Sql.ofRight (.owner)) (Sql.ofLeft (.pence)).sumOrZero
    |> .ordered Sql.byTotal.descending
    |> .thenBy Sql.byKey.byCodePoint.ascending
-- end groups

def jobById (id: Nat): Sql.Query Shop Job := Jobs.table.all |> .whereIs (.id) id

-- begin handlers
@[json]
type Hire = { name: Text }

--| Takes a mechanic on. The database refuses a name somebody has.
def hired (hire: Hire): {Sql Shop, Fail, Throw ApiError} Response :=
  match (Mechanics.table.add (id => { id, name = hire.name })).save with
    | Ok id => Http.created [codec := Json.digits] id
    | Err (Taken _) => Http.refuse Status.conflict "name_taken" "there is a mechanic of that name"
    | Err _ => Http.refuse Status.conflict "not_hired" "the mechanic could not be added"

--| Gives a job to a mechanic: 404 for no such job, 409 for no such mechanic.
def given (job mechanic: Nat): {Sql Shop, Fail, Throw ApiError} Response :=
  match (Jobs.table.setExisting [Sql.to (.mechanic) (Some mechanic)] (.id) (Sql.is job)).save with
    | Ok _ => Http.noContent
    | Err (NoSuchRow _) => Http.refuse Status.notFound "no_such_job" "no job has that number"
    | Err _ => Http.refuse Status.conflict "no_such_mechanic" "no mechanic has that number"
-- end handlers

def respond (request: Request): {Throw ApiError, Fail, Sql Shop} Response :=
  Http.Routes.respond
    [
      Route.on Post (Path.from "mechanics" |> .body Hire) hired,
      Route.on Post
        (Path.from "jobs" |> .hole (Hole.nat "job") |> .at "mechanic" |> .hole (Hole.nat "mechanic"))
        ((job, mechanic) => given job mechanic),
      Route.fixed Get (Path.from "jobs" |> .at "waiting") (() => Http.ok (waiting.fetch.map .bike)),
      Route.fixed Get (Path.from "jobs" |> .at "assigned") (() =>
        Http.ok (assigned.fetch.map (line => "${line.bike}: ${line.mechanic}"))),
      Route.fixed Get (Path.from "owners" |> .at "spent") (() =>
        Http.ok (spent.fetch.map (group => "${group.key}: ${group.total}")))
    ]
    request

-- begin tests
def shop: Shop := {
  mechanics = [{ id = 1, name = "mo" }, { id = 2, name = "sam" }],
  jobs = [
    { id = 1, bike = "red tourer", owner = "ada", done = True, mechanic = Some 2 },
    { id = 2, bike = "tandem", owner = "ada", done = True, mechanic = Some 1 },
    { id = 3, bike = "blue folder", owner = "bob", done = True, mechanic = Some 2 },
    { id = 4, bike = "trike", owner = "cy", done = False, mechanic = None }
  ],
  charges = [{ job = 1, pence = 2500 }, { job = 2, pence = 4000 }, { job = 3, pence = 900 }]
}

test "a job nobody has taken on is waiting, and in no line of the join" :=
  waiting.run shop |> .map .bike == ["trike"]
    ∧ assigned.run shop
      == [
        { bike = "red tourer", mechanic = "sam" },
        { bike = "tandem", mechanic = "mo" },
        { bike = "blue folder", mechanic = "sam" }
      ]

test "each owner's total; cy, with no charge, has no group" :=
  spent.run shop == [{ key = "ada", total = 6500 }, { key = "bob", total = 900 }]
-- end tests

test "a mechanic's jobs" := (jobsFor 2).run shop |> .map .id == [1, 3]

def statuses (way: Sql.Way) (requests: List Request): List Nat :=
  (Sql.onModel shop way (() => requests.map (request => (Http.answer respond request).status.code))).snd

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

def main (): {IO, Fail, Partial} () := Net.real (() =>
  Entropy.system (() =>
    Clock.real (() =>
      Env.real (() =>
        Sql.overPostgres (Postgres.Settings.fromEnv "WORKSHOP_DB") Schema.current (tables := Tables.all) (() =>
          Http.serveWith (port := 8080) (request => respond request))))))
