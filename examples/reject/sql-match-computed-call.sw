-- expect-error: E-TYPE-MISMATCH
-- The wrong `way` for the second read, as in sql-match-wrong-way.sw, in a
-- handler that also asks another service. The goal of the check whose error is
-- reported has computed `means` away; the error still says which call it has.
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

--| Another service: what the parts for a bicycle cost.
ability Parts where
  priceOf: Text → {Parts} Nat

--| A stand-in for the other service: it answers `pence` whatever it is
--| asked, every time, and never fails.
def Parts.always (pence: Nat) (prog: () → {Parts | e} a): {e} a :=
  handle prog() with
    | return result => result
    | Parts.priceOf bike, resume => resume pence

def twice (id: Nat): {Sql Shop, Parts, Fail, Throw Text} Text := match (jobById id).first.fetch with
  | None => Throw.throw "no job has that number"
  | Some job =>
    let pence := Parts.priceOf job.bike
    Sql.transaction (() =>
      match (jobById id).first.fetch with
        | None => Throw.throw "no job has that number"
        | Some now =>
          match (finish id pence).save with
            | Ok _ => now.bike
            | Err _ => Throw.throw "that job was finished before")

theorem twiceKeeps ∀ (shop: Shop) (way: Sql.Way) (id pence: Nat) (before: shop.Charged):
    Sql.keeps Shop.Charged shop way (() =>
      Fail.toResult (() => Throw.toResult (() => Parts.always pence (() => twice id)))) :=
  match Sql.Closed.aroundIs with
    | Witness closed same =>
      match found: (jobById id).first.means way shop with
        | None => before
        | Some job =>
          rewrite same then
            (
              before,
              now kept =>
                match again: (jobById id).first.means way now with
                  | None => kept
                  | Some current =>
                    match saved: (finish id pence).apply now with
                      | Ok after => finishCharged now after id pence kept saved
                      | Err clash => kept
            )
