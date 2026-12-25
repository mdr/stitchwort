-- expect-error: E-TYPE-MISMATCH
-- A handler that reads the same row twice. The proof has `way` for the second
-- read too, where the goal has `way.asked`: the error in the arm shows it.
-- With `_` there the goal says what it is: sql-match-hole.sw.
import Std (Fail, List, Nat, Option, Result, Sql, Text, Throw)

@[sql]
type Job = { id: Nat, bike: Text, done: Bool }

@[sql]
type Charge = { job: Nat, pence: Nat }

type Shop = { jobs: List Job, charges: List Charge }

def Jobs.table: Sql.Table Shop Job := Sql.table .jobs (key := .id)

def Charges.table: Sql.Table Shop Charge := Sql.table .charges (key := .job)

def jobById (id: Nat): Sql.Query Shop Job := Jobs.table.all |> .whereIs (.id) id

--| Marks a job done and records its charge, both or neither.
def finish (id pence: Nat): Sql.Write Shop :=
  Jobs.table.set [Sql.to (.done) True] (.id) (Sql.is id) |> .then (Charges.table.insert { job = id, pence })

--| Every finished job has its charge. No constraint in a database says
--| this: it holds only if every write keeps it.
def Shop.Charged (shop: Shop): Prop := ∀ (j ∈ shop.jobs) => j.done = True → ∃ (c ∈ shop.charges) => c.job = j.id

--| The write keeps the rule in any shop that keeps it: the job it marks is the one it charges for.
theorem finishCharged ∀ (shop after: Shop) (id pence: Nat) (before: shop.Charged)
    (done: (finish id pence).apply shop = Ok after):
    after.Charged :=
  (rewrite (finish id pence).savedIs shop after done then
    (j member wasDone =>
      match List.memMapIf _ _ _ j member with
        | (old, _, Inl (isIt, same)) => (_, Inl byComputing, rewrite same then (Sql.isSound (.id) id old isIt).flipped)
        | (old, wasThere, Inr (_, same)) =>
          match before old wasThere (rewrite <- same then wasDone) with
            | (c, cMember, cIsIts) => (c, Inr cMember, rewrite same then cIsIts)))

--| Looks twice, and then writes: three operations, and others may come between.
@[allow "split-transaction"] -- `finish` keeps the rule in whatever shop it finds: `twiceKeeps`
def twice (id pence: Nat): {Sql Shop, Fail} Bool := match (jobById id).first.fetch with
  | None => False
  | Some _ =>
    match (jobById id).first.fetch with
      | None => False
      | Some _ =>
        match (finish id pence).save with
          | Ok _ => True
          | Err _ => False

theorem twiceKeeps ∀ (shop: Shop) (way: Sql.Way) (id pence: Nat) (before: shop.Charged):
    Sql.keeps Shop.Charged shop way (() => Fail.toResult (() => twice id pence)) :=
  match found: (jobById id).first.means way shop with
    | None => before
    | Some job => (
      before,
      now kept =>
        match again: (jobById id).first.means way now with
          | None => kept
          | Some current => (
            kept,
            later keptLater =>
              match saved: (finish id pence).apply later with
                | Ok after => finishCharged later after id pence keptLater saved
                | Err clash => keptLater
          )
    )
