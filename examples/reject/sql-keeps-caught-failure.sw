-- expect-error: E-TYPE-MISMATCH
-- A handler that catches a failed read and then writes
-- (accept/sql-keeps-failures.sw): the proof it has with `Sql.keeps`, where no
-- read fails, is not enough with `Sql.keepsThroughFailures`.
import Std (Fail, List, Nat, Option, Result, Sql, Text)

type Job = { id: Nat, bike: Text, done: Bool }
type Charge = { job: Nat, pence: Nat }
type Shop = { jobs: List Job, charges: List Charge }

def Jobs.table: Sql.Table Shop Job :=
  Sql.table "jobs"
    (.jobs)
    (Sql.Shape.of (id bike done => { id, bike, done }) |> .with (.id) |> .with (.bike) |> .with (.done))
    (whole := job => byComputing)
    (key := (.id))

def Charges.table: Sql.Table Shop Charge :=
  Sql.table "charges"
    (.charges)
    (Sql.Shape.of (job pence => { job, pence }) |> .with (.job) |> .with (.pence))
    (whole := charge => byComputing)
    (key := (.job))

def jobById (id: Nat): Sql.Query Shop Job := Jobs.table.all |> .whereIs (.id) id

--| Every finished job has its charge. No constraint in a database says
--| this: it holds only if every write keeps it.
def Shop.Charged (shop: Shop): Prop := ∀ (j ∈ shop.jobs) => j.done = True → ∃ (c ∈ shop.charges) => c.job = j.id

--| WRONG: when the read fails it marks the job done and charges nothing.
--| With `Sql.keeps` this is proved, since there no read ever fails.
def careless (id: Nat): {Sql Shop, Fail} Text := match Fail.toResult (() => (jobById id).first.fetch) with
  | Ok _ => "looked"
  | Err _ =>
    let _ := (Jobs.table.set [Sql.to (.done) True] (.id) (Sql.is id)).save
    "marked done"

theorem carelessKeeps ∀ (shop: Shop) (way: Sql.Way) (why: Text) (id: Nat) (before: shop.Charged):
    Sql.keepsThroughFailures Shop.Charged shop way why (() => Fail.toResult (() => careless id)) :=
  before
