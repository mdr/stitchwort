-- expect-error: E-TYPE-MISMATCH
-- `small` doesn't read the clock, and `Sql.StepsCalling.noCalls` is for a part
-- that does. A note names the law of the same family that fits, for a proof that
-- was carried to the clock first and for one that wasn't. (SW-8749)
import Std (Clock, Fail, Http, List, Nat, Sql, Text, Throw)

@[sql]
type Job = { id: Nat, advice: Text }

type Shop = { jobs: List Job }

def Jobs.table: Sql.Table Shop Job := Sql.table .jobs (key := .id)

def small (job: Job): {Sql Shop, Fail, Throw Text} () := match (Jobs.table.insert job).save with
  | Ok _ => ()
  | Err _ => Throw.throw "taken"

theorem carriedTwice ∀ (rule: Shop → Prop) (job: Job)
    (steps: Sql.Steps rule (() => small job)):
    Sql.StepsCalling rule (() => small job) :=
  Sql.StepsCalling.noCalls (Sql.Steps.withClock steps)

theorem asItIs ∀ (rule: Shop → Prop) (job: Job)
    (steps: Sql.Steps rule (() => small job)):
    Sql.StepsCalling rule (() => small job) :=
  Sql.StepsCalling.noCalls steps
