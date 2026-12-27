-- expect-error: E-TYPE-MISMATCH
-- The law of a loop, for `jobs.forEach note`, which has the abilities of `note`
-- and is moved to the program's as a whole. That isn't what is wrong, since the
-- law is tried with the loop moved too: what is given for an item doesn't prove
-- it, and the error marks that (SW-8873). Where trying that takes too many steps,
-- as `cases` does over a write, it says so.
import Std (Clock, Fail, List, Nat, Sql, Text, Throw, byComputing)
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

def noteAll (jobs: List Job): {Client, Clock, Sql Shop, Fail} () := jobs.forEach note

-- The fact is about `one` and not about the item.
theorem another ∀ [rule: Shop → Prop] (keeps: ∀ (job: Job) => (Jobs.table.insertOrChange job).Keeps rule)
    (jobs: List Job) (one: Job):
    Sql.WorkerSteps rule (() => noteAll jobs) :=
  Sql.WorkerSteps.forEach (job => noteSteps keeps one)

-- Whether the write of `note` keeps the rule is what nothing says.
theorem unproved ∀ [rule: Shop → Prop] (jobs: List Job): Sql.WorkerSteps rule (() => noteAll jobs) :=
  Sql.WorkerSteps.forEach (job => cases)

def noteEach (jobs: List Job): {Sql Shop, Fail, Throw Text} () := jobs.forEach note

-- It writes, so it doesn't only read.
theorem reads ∀ (jobs: List Job): Sql.OnlyReads (() => noteEach jobs) := rule => Sql.Steps.forEach (job => cases)
