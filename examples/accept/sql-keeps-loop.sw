-- Handlers that loop over what they read, and a rule that leans on a table's
-- key. What only reads keeps every rule, and `Sql.Steps` proves it a loop at a
-- time, with nothing said of what the loop comes to; a loop that writes keeps
-- a rule that each turn of it keeps. `Sql.Table.Keyed` is the fact that no
-- two rows share the key. sql-keeps.sw is `Sql.keeps` itself.
import Std (Clock, Fail, Instant, List, Nat, Option, Sql, Text, Throw)

type Job = { id: Nat, bike: Text, quoted: Nat, spent: Nat }
type Part = { id: Nat, job: Nat, name: Text }
type Shop = { jobs: List Job, parts: List Part }

def Jobs.table: Sql.Table Shop Job :=
  Sql.table "jobs"
    (.jobs)
    (Sql.Shape.of (id bike quoted spent => { id, bike, quoted, spent })
      |> .with (.id)
      |> .with (.bike)
      |> .with (.quoted)
      |> .with (.spent))
    (key := (.id))

def Parts.table: Sql.Table Shop Part :=
  Sql.table "parts"
    (.parts)
    (Sql.Shape.of (id job name => { id, job, name }) |> .with (.id) |> .with (.job) |> .with (.name))
    (key := (.id))

def jobById (id: Nat): Sql.Query Shop Job := Jobs.table.all |> .whereIs (.id) id
def partsOf (job: Nat): Sql.Query Shop Part := Parts.table.all |> .whereIs (.job) job

--| One query for the jobs and one for each job's parts, in a transaction.
def listing: {Sql Shop, Fail, Throw Text} List Text :=
  Sql.transaction (() => Jobs.table.all.fetch.flatMap (job => (partsOf job.id).fetch.map .name))

--| It keeps any rule at all: every step is a read. The loop is one word, and
--| the proof doesn't say what it comes to.
theorem listingKeeps ∀ (rule: Shop → Prop) (shop: Shop) (way: Sql.Way) (before: rule shop):
    Sql.keeps rule shop way (() => Fail.toResult (() => Throw.toResult (() => listing))) :=
  Sql.Steps.keeps (Sql.Steps.transaction (now way kept => Sql.Steps.flatMap (job now way kept => byComputing))) before

--| The same reads with no transaction round them, after a look at the clock,
--| and with a read in a `match` whose query is made of an earlier answer.
def oldest (id: Nat): {Sql Shop, Fail, Clock, Throw Text} (Instant, List Text) :=
  let at := Clock.now ()
  match (jobById id).first.fetch with
    | None => Throw.throw "no job has that number"
    | Some job =>
      let sameBike := (Jobs.table.all |> .whereIs (.bike) job.bike).fetch
      (at, sameBike.flatMap (other => (partsOf other.id).fetch.map .name))

--| Other requests may change the shop between any two of these reads, and the
--| rule is kept.
theorem oldestKeeps ∀ (rule: Shop → Prop) (shop: Shop) (way: Sql.Way) (at: Instant) (id: Nat) (before: rule shop):
    Sql.keeps rule shop way (() => Clock.fixed at (() => Fail.toResult (() => Throw.toResult (() => oldest id)))) :=
  Sql.StepsWithClock.keeps
    (time now way kept =>
      match (jobById id).first.means way now with
        | None => .impossible
        | Some job => now way kept =>
          Sql.StepsWithClock.flatMapThen (other now way kept => byComputing) (all => byComputing))
    before

--| No job has had more spent on it than was quoted.
def Shop.WithinQuotes (shop: Shop): Prop := ∀ (job ∈ shop.jobs) => job.spent ≤ job.quoted

--| Takes the jobs with these numbers off the books, one write each.
def tidied (ids: List Nat): {Sql Shop, Fail, Throw Text} () := Sql.transaction (() =>
  ids.forEach (id =>
    match (Jobs.table.delete (.id) (Sql.is id)).save with
      | Ok _ => ()
      | Err _ => Throw.throw "a job could not be removed"))

theorem deletedWithin ∀ (shop after: Shop) (id: Nat) (before: shop.WithinQuotes)
    (done: (Jobs.table.delete (.id) (Sql.is id)).apply shop = Ok after):
    after.WithinQuotes :=
  rewrite (Jobs.table.delete (.id) (Sql.is id)).savedIs shop after done then
    (job member => before job (List.memFilter _ _ member).left)

--| A loop that writes: each turn keeps the rule in any shop that keeps it, so
--| the loop does.
theorem tidiedKeeps ∀ (shop: Shop) (way: Sql.Way) (ids: List Nat) (before: shop.WithinQuotes):
    Sql.keeps Shop.WithinQuotes shop way (() => Fail.toResult (() => Throw.toResult (() => tidied ids))) :=
  Sql.Steps.keeps
    (Sql.Steps.transaction
      (Sql.Steps.forEach (id now kept =>
        match ran: (Jobs.table.delete (.id) (Sql.is id)).apply now with
          | Ok after => (deletedWithin now after id kept ran, byComputing)
          | Err _ => .impossible)))
    before

--| Raises a job's quote by what is asked, from the quote it read.
def raise (job: Job) (by: Nat): Sql.Write Shop :=
  Jobs.table.set [Sql.to (.quoted) (job.quoted + by)] (.id) (Sql.is job.id)

--| The rule with the table's key beside it. Without `keyed`, two jobs of one
--| number could be in the shop, one read and both raised to its quote.
type Sound (shop: Shop): Prop = {
  within: shop.WithinQuotes,
  keyed: Jobs.table.Keyed shop
}

--| The job changed is the job read, since no two have one number.
theorem raiseSound ∀ (shop after: Shop) (job: Job) (by: Nat)
    (before: Sound shop)
    (member: job ∈ shop.jobs)
    (done: (raise job by).apply shop = Ok after):
    Sound after :=
  {
    within = rewrite (raise job by).savedIs shop after done then
      (each inAfter =>
        match List.memMapIf _ _ _ each inAfter with
          | (old, was, Inl (isIt, same)) =>
            let theOne: old = job :=
              Jobs.table.sameRow
                (.id)
                before.keyed
                was
                member
                (Sql.isSound (.id) job.id old isIt)
                byComputing
                byComputing
            let within := before.within job member
            rewrite same, theOne then arithmetic
          | (old, was, Inr (_, same)) => rewrite same then before.within old was),
    keyed = Sql.Table.setKeyed (.id) (Sql.is job.id) done
  }
