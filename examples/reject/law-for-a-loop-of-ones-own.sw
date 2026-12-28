-- expect-error: E-TYPE-MISMATCH
-- A law about a loop that the library has no equation for (`each`), used where the
-- loop is over a function given by its name, and so is moved to the program's
-- abilities as a whole. The note says to write the lambda, and for `inside`, whose
-- type lacks the row too, both (SW-8790). `written` has what it says, and checks.
import Std (Clock, Fail, List, Nat, Sql, Text)
import Std.Http (Client)

@[sql]
type Job = { id: Nat, bike: Text }

type Shop = { jobs: List Job }

def Jobs.table: Sql.Table Shop Job := Sql.table .jobs (key := .id)

def note (job: Job): {Sql Shop, Fail} () := match (Jobs.table.insertOrChange job).save with
  | Ok _ => ()
  | Err _ => Fail.fail "not saved"

def each (jobs: List Job) (act: Job → {e} ()): {e} () := match jobs with
  | [] => ()
  | [job, ..rest] => act job; each rest act

type EachSteps (rule: Shop → Prop): Prop =
  ∀ (jobs: List Job) (act: Job → {Client, Clock, Sql Shop, Fail} ()) => (∀ (job: Job) => Sql.WorkerSteps rule (() =>
    act job))
    → Sql.WorkerSteps rule (() => each jobs act)

def noteLambda (jobs: List Job): {Client, Clock, Sql Shop, Fail} () := each jobs (job => note job)

theorem written ∀ [rule: Shop → Prop]
    (eachSteps: EachSteps rule)
    (noteSteps: ∀ (job: Job) => Sql.WorkerSteps rule (() => note job)) (jobs: List Job):
    Sql.WorkerSteps rule (() => noteLambda jobs) :=
  eachSteps _ _ (job => noteSteps job)

def noteAll (jobs: List Job): {Client, Clock, Sql Shop, Fail} () := each jobs note

theorem byName ∀ [rule: Shop → Prop]
    (eachSteps: EachSteps rule)
    (noteSteps: ∀ (job: Job) => Sql.WorkerSteps rule (() => note job)) (jobs: List Job):
    Sql.WorkerSteps rule (() => noteAll jobs) :=
  eachSteps _ _ (job => noteSteps job)

def noteStored (jobs: List Job): {Sql Shop, Fail} () := each jobs note

theorem inside ∀ [rule: Shop → Prop]
    (eachSteps: EachSteps rule)
    (noteSteps: ∀ (job: Job) => Sql.WorkerSteps rule (() => note job)) (jobs: List Job):
    Sql.WorkerSteps rule (() => noteStored jobs) :=
  eachSteps _ _ (job => noteSteps job)
