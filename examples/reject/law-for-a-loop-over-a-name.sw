-- expect-error: E-TYPE-MISMATCH
-- The law of a loop, for `jobs.forEach note`: the loop has the abilities of
-- `note`, whatever row the program's type names, and is moved to that row. The
-- note says to write the lambda, and for `inside`, whose type lacks the row too,
-- both (SW-8790). `written` has what it says, and checks.
import Std (Clock, Fail, List, Nat, Sql, Text, byComputing)
import Std.Http (Client)

@[sql]
type Job = { id: Nat, bike: Text }

type Shop = { jobs: List Job }

def Jobs.table: Sql.Table Shop Job := Sql.table .jobs (key := .id)

def note (job: Job): {Sql Shop, Fail} () := match (Jobs.table.insertOrChange job).save with
  | Ok _ => ()
  | Err _ => Fail.fail "not saved"

theorem noteSteps ∀ [rule: Shop → Prop] (keeps: ∀ (job: Job) => (Jobs.table.insertOrChange job).Keeps rule) (job: Job):
    Sql.WorkerSteps rule (() => note job) :=
  Sql.WorkerSteps.onlySql (now kept => (keeps job).step kept (saved := byComputing) (refused := _ => .impossible))

def noteLambda (jobs: List Job): {Client, Clock, Sql Shop, Fail} () := jobs.forEach (job => note job)

theorem written ∀ [rule: Shop → Prop]
    (keeps: ∀ (job: Job) => (Jobs.table.insertOrChange job).Keeps rule) (jobs: List Job):
    Sql.WorkerSteps rule (() => noteLambda jobs) :=
  Sql.WorkerSteps.forEach (job => noteSteps keeps job)

def noteAll (jobs: List Job): {Client, Clock, Sql Shop, Fail} () := jobs.forEach note

theorem byName ∀ [rule: Shop → Prop]
    (keeps: ∀ (job: Job) => (Jobs.table.insertOrChange job).Keeps rule) (jobs: List Job):
    Sql.WorkerSteps rule (() => noteAll jobs) :=
  Sql.WorkerSteps.forEach (job => noteSteps keeps job)

def noteStored (jobs: List Job): {Sql Shop, Fail} () := jobs.forEach note

theorem inside ∀ [rule: Shop → Prop]
    (keeps: ∀ (job: Job) => (Jobs.table.insertOrChange job).Keeps rule) (jobs: List Job):
    Sql.WorkerSteps rule (() => noteStored jobs) :=
  Sql.WorkerSteps.forEach (job => noteSteps keeps job)
