-- Chapter 14: numbers of two things that travel together, each with a type of
-- its own, in a table, a link, a query, a body and an address.
import Std (DecEq, Fail, Http, List, Nat, Sql, Text, Throw, byComputing)
import Std.Http (ApiError, Hole, Path, Request, Response, Route, Status)
import Std.Http.Method (Get, Post)
import Std.Sql.Way (Kept)

-- begin ids
@[json, json.digits]
type JobId = new Nat

@[json, json.digits]
type MechanicId = new Nat

instance JobId.stored: Sql.Stored JobId := Sql.Stored.through .value JobId (id => byComputing)
instance MechanicId.stored: Sql.Stored MechanicId := Sql.Stored.through .value MechanicId (id => byComputing)

def MechanicId.hole: Hole MechanicId := (Hole.nat "mechanic").as "MechanicId" MechanicId .value
-- end ids

@[sql]
type Job = { id: Nat, bike: Text }

@[sql]
type Mechanic = { id: Nat, name: Text }

-- begin tasks
--| A mechanic's part in a job, of which a job may have several.
@[sql]
type Task = { id: Nat, job: JobId, mechanic: MechanicId }

type Shop = { jobs: List Job, mechanics: List Mechanic, tasks: List Task }

def Shop.taskJob: Sql.Link Shop Task Job := Sql.link .tasks .job (to := .jobs) (key := .id)
def Shop.taskMechanic: Sql.Link Shop Task Mechanic := Sql.link .tasks .mechanic (to := .mechanics) (key := .id)
-- end tasks

def Jobs.table: Sql.Table Shop Job := Sql.table .jobs (key := .id) |> .withMade .id |> .referredToBy Shop.taskJob

def Mechanics.table: Sql.Table Shop Mechanic :=
  Sql.table .mechanics (key := .id) |> .withMade .id |> .referredToBy Shop.taskMechanic

def Tasks.table: Sql.Table Shop Task :=
  Sql.table .tasks (key := .id) |> .withMade .id |> .refersBy Shop.taskJob |> .refersBy Shop.taskMechanic

-- begin handlers
@[json]
type Assigning = { job: JobId, mechanic: MechanicId }

def assigned (job: JobId) (mechanic: MechanicId): {Sql Shop, Fail, Throw ApiError} Response :=
  match (Tasks.table.add (id => { id, job, mechanic })).save with
    | Ok _ => Http.noContent
    | Err _ => Http.refuse Status.conflict "not_assigned" "there is no such job or no such mechanic"

def jobsOf (mechanic: MechanicId): {Sql Shop, Fail} Response :=
  Http.ok ((Tasks.table.all |> .whereIs .mechanic mechanic |> .orderBy .id).fetch.map .job)

def respond (request: Request): {Throw ApiError, Fail, Sql Shop} Response :=
  Http.Routes.respond
    [
      Route.on Post (Path.from "tasks" |> .body Assigning) (task => assigned task.job task.mechanic),
      Route.on Get (Path.from "mechanics" |> .hole MechanicId.hole |> .at "jobs") jobsOf
    ]
    request
-- end handlers

instance JobId.ranked: Sql.Ranked JobId := Sql.Ranked.through .value (id => byComputing)

--| Every task, those of a job together.
def byJob: Sql.Ordered Shop Task Task := Tasks.table.all |> .orderBy .job |> .thenBy (Sql.ascending .id)

def shop: Shop := {
  jobs = [{ id = 1, bike = "tandem" }, { id = 2, bike = "trike" }, { id = 3, bike = "red tourer" }],
  mechanics = [{ id = 1, name = "mo" }, { id = 2, name = "sam" }],
  tasks = []
}

test "a task by its two numbers, in JSON and in an address as plain numbers are" :=
  let (after, answers) := Sql.onModel shop Kept (() =>
    [Http.Test.postText "/tasks" "{\"job\":3,\"mechanic\":2}", Http.Test.get "/mechanics/2/jobs"].map (request =>
      (Http.answer respond request).body.toText.getOr ""))
  after.tasks == [{ id = 1, job = JobId 3, mechanic = MechanicId 2 }] ∧ answers == ["", "[3]"]

test "the tasks are sorted by the number of the job" :=
  let tasks := [
    { id = 1, job = JobId 3, mechanic = MechanicId 1 },
    { id = 2, job = JobId 1, mechanic = MechanicId 2 },
    { id = 3, job = JobId 3, mechanic = MechanicId 2 }
  ]
  let (_, found) := Sql.onModel { shop | tasks } Kept (() => Fail.toResult (() => byJob.fetch.map .id))
  found == Ok [2, 1, 3]

--| Which tasks a query for one job finds.
theorem ofJob ∀ (job: JobId) (task: Task): ((Sql.is job).on .job).holds task = (task.job == job) :=
  Sql.isHolds .job job task (_ => byComputing)

-- begin proof
theorem goesWith ∀ (task: Task) (job: Job): Shop.taskJob.toTarget.matches task job = (JobId job.id == task.job) := cases

--| Every task's job is there.
theorem jobThere ∀ (shop: Shop) (task: Task) (sound: Tasks.table.Enforced shop)
    (there: task ∈ shop.tasks):
    ∃ (job ∈ shop.jobs) => JobId job.id = task.job :=
  let (job, inJobs, matches) := Tasks.table.pointsAtRow Shop.taskJob sound.linked there byComputing
  (job, inJobs, DecEq.sound (rewrite <- goesWith task job then matches))
-- end proof
