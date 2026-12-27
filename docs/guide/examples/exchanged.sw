-- Chapter 15: a slip that every theorem allows. The one route hands the job's
-- number to the mechanic and the mechanic's to the job, and so does the
-- proof's line about it.
import Std (Fail, Http, List, Nat, SafeNat, Sql, Text, Throw, auto)
import Std.Http (ApiError, Path, Request, Response, Route, Status)
import Std.Http.Method (Post)
import Std.Sql.Way (Kept)

@[sql]
type Job = { id: Nat, bike: Text }

@[sql]
type Mechanic = { id: Nat, name: Text }

@[sql]
type Task = { id: Nat, job: Nat, mechanic: Nat }

type Shop = { jobs: List Job, mechanics: List Mechanic, tasks: List Task }

def Shop.taskJob: Sql.Link Shop Task Job := Sql.link .tasks .job (to := .jobs) (key := .id)
def Shop.taskMechanic: Sql.Link Shop Task Mechanic := Sql.link .tasks .mechanic (to := .mechanics) (key := .id)

def Tasks.table: Sql.Table Shop Task :=
  Sql.table .tasks (key := .id) |> .withMade .id |> .refersBy Shop.taskJob |> .refersBy Shop.taskMechanic

@[json]
type Assigning = { job: SafeNat, mechanic: SafeNat }

-- begin route
def assigned (job mechanic: Nat): {Sql Shop, Fail, Throw ApiError} Response :=
  match (Tasks.table.add (id => { id, job, mechanic })).save with
    | Ok _ => Http.noContent
    | Err _ => Http.refuse Status.conflict "not_assigned" "there is no such job or no such mechanic"

def respond (request: Request): {Throw ApiError, Fail, Sql Shop} Response :=
  Http.Routes.respond
    [Route.on Post (Path.from "tasks" |> .body Assigning) (task => assigned task.mechanic.toNat task.job.toNat)]
    request
-- end route

theorem tasksKeep: Tasks.table.Keeps Tasks.table.Enforced := _ _ _ _ => auto

-- begin proof
--| Whichever job and mechanic are given, each task's job and mechanic are there.
theorem assignedKeeps ∀ (shop: Shop) (way: Sql.Way) (job mechanic: Nat) (before: Tasks.table.Enforced shop):
    Sql.keeps Tasks.table.Enforced shop way (Sql.outcome (() => assigned job mechanic)) :=
  match ran: (Tasks.table.add (id => { id, job, mechanic })).onModel way shop with
    | Err _ => before
    | Ok (id, after) => tasksKeep.add before (Sql.Add.onModelSaved _ way shop after id ran)

theorem everyRequestKeeps ∀ (shop: Shop) (way: Sql.Way) (request: Request) (before: Tasks.table.Enforced shop):
    Sql.keeps Tasks.table.Enforced shop way (Sql.outcome (() => respond request)) :=
  Http.Routes.everyHandler _ request
    (answer => Sql.keeps Tasks.table.Enforced shop way (Sql.outcome (() => answer ())))
    (error => before)
    (Route.handles (task => assignedKeeps shop way task.mechanic.toNat task.job.toNat before), ())
-- end proof

-- begin tests
def shop: Shop := {
  jobs = [{ id = 1, bike = "tandem" }, { id = 2, bike = "trike" }],
  mechanics = [{ id = 1, name = "mo" }, { id = 2, name = "sam" }],
  tasks = []
}

--| The job and the mechanic of each task, after one is asked for.
def tasksAfter (job mechanic: Nat): List (Nat, Nat) :=
  let ask := Http.Test.postText "/tasks" "{\"job\":${job},\"mechanic\":${mechanic}}"
  let (after, _) := Sql.onModel shop Kept (() => (Http.answer respond ask).status.code)
  after.tasks.map (task => (task.job, task.mechanic))

test "with one number for both, nothing shows" := tasksAfter (job := 1) (mechanic := 1) == [(1, 1)]
test "with two, the slip does: this is mechanic 1 on job 2" := tasksAfter (job := 1) (mechanic := 2) == [(2, 1)]
-- end tests
