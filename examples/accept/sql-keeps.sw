-- `Sql.keeps`: a rule about a handler that does several things to the database
-- with no transaction round them, so that other requests can come between.
-- Two handlers of a workshop that keep their rule all the same, and why; the
-- one that doesn't is in sql-keeps-race.sw. The guide's chapter 15 proves one of a
-- whole service, and docs/proposals/outside-a-transaction.md is the design.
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

--| Reads, then writes, with a gap between.
@[allow "split-transaction"] -- `finish` keeps the rule in whatever shop it finds: `finishedKeeps`
def finished (id pence: Nat): {Sql Shop, Fail, Throw Text} Text := match (jobById id).first.fetch with
  | None => Throw.throw "no job has that number"
  | Some job =>
    match (finish id pence).save with
      | Ok _ => job.bike
      | Err _ => Throw.throw "that job was finished before"

--| `Sql.outcome` turns a program's refusals and failures into values, as a
--| service does, and is no more than the two handlers for that. A program that
--| never refuses fits it too, as it fits the type of `service`.
theorem outcomeWrittenOut ∀ (shop: Shop) (way: Sql.Way) (id: Nat):
    Sql.keeps Shop.Charged shop way (Sql.outcome [r := Text] (() => (jobById id).first.fetch))
      = (let service: () → {Throw Text, Fail, Sql Shop} Option Job := () => (jobById id).first.fetch;
         Sql.keeps Shop.Charged shop way (() => Fail.toResult (() => Throw.toResult service))) :=
  byComputing

--| It keeps the rule, since the write does in whatever shop it finds. At the
--| gap the proof gives a pair: the rule holds there (`before`), and it holds
--| after the write in any later shop, `now`, that `kept` it.
theorem finishedKeeps ∀ (shop: Shop) (way: Sql.Way) (id pence: Nat) (before: shop.Charged):
    Sql.keeps Shop.Charged shop way (Sql.outcome (() => finished id pence)) :=
  match found: (jobById id).first.means way shop with
    | None => before
    | Some job => (
      before,
      now kept =>
        match saved: (finish id pence).apply now with
          | Ok after => finishCharged now after id pence kept saved
          | Err clash => kept
    )

--| Another service: what the parts for a bicycle cost.
ability Parts where
  priceOf: Text → {Parts} Nat

--| A stand-in for the other service: it answers `pence` whatever it is
--| asked, every time, and never fails.
def Parts.always (pence: Nat) (prog: () → {Parts | e} a): {e} a :=
  handle prog() with
    | return result => result
    | Parts.priceOf bike, resume => resume pence

--| Asks the other service between a read and a write. That can't be done in a
--| transaction, whose body may only use the database. So it reads, asks, and
--| then reads again, decides and writes in one transaction.
def billed (id: Nat): {Sql Shop, Parts, Fail, Throw Text} Text := match (jobById id).first.fetch with
  | None => Throw.throw "no job has that number"
  | Some job =>
    let pence := Parts.priceOf job.bike
    Sql.transaction (() =>
      match (jobById id).first.fetch with
        | None => Throw.throw "no job has that number"
        | Some now =>
          if now.bike != job.bike then Throw.throw "the job has changed"
          else
            match (finish id pence).save with
              | Ok _ => now.bike
              | Err _ => Throw.throw "that job was finished before")

--| One call, any price: whatever the other service answers `billed`, the
--| rule is kept. It is a theorem about the stand-in, so it would say too
--| little of a handler that asks twice, which could be given two prices, or
--| of a call that fails. For calls over HTTP there is `Sql.StepsCalling`, which
--| covers both. The first read is answered `way` and the second
--| `way.asked`, since a database may give the rows of each in an order of its
--| own.
theorem billedKeeps ∀ (shop: Shop) (way: Sql.Way) (id pence: Nat) (before: shop.Charged):
    Sql.keeps Shop.Charged shop way (() =>
      Fail.toResult (() => Throw.toResult (() => Parts.always pence (() => billed id)))) :=
  match Sql.Closed.aroundIs with
    | Witness closed same =>
      match found: (jobById id).first.means way shop with
        | None => before
        | Some job =>
          rewrite same then
            (
              before,
              now kept =>
                match again: (jobById id).first.means way.asked now with
                  | None => kept
                  | Some current =>
                    match changed: current.bike != job.bike with
                      | True => kept
                      | False =>
                        match saved: (finish id pence).apply now with
                          | Ok after => finishCharged now after id pence kept saved
                          | Err clash => kept
            )
