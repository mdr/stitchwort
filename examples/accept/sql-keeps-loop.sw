-- Handlers that loop over what they read, and a rule that leans on a table's
-- key. What only reads keeps every rule, and `Sql.Steps` proves it a loop at a
-- time, with nothing said of what the loop comes to; a loop that writes keeps
-- a rule that each turn of it keeps. `Sql.Table.Keyed` is the fact that no
-- two rows share the key. sql-keeps.sw is `Sql.keeps` itself.
import Std (Clock, Fail, Instant, List, Nat, Option, Sql, Text, Throw)

@[sql]
type Job = { id: Nat, bike: Text, quoted: Nat, spent: Nat }
@[sql]
type Part = { id: Nat, job: Nat, name: Text }
type Shop = { jobs: List Job, parts: List Part }

def Jobs.table: Sql.Table Shop Job := Sql.table .jobs (key := .id)
def Parts.table: Sql.Table Shop Part := Sql.table .parts (key := .id)

def jobById (id: Nat): Sql.Query Shop Job := Jobs.table.all |> .whereIs .id id
def partsOf (job: Nat): Sql.Query Shop Part := Parts.table.all |> .whereIs .job job

--| One query for the jobs and one for each job's parts, in a transaction.
def listing: {Sql Shop, Fail, Throw Text} List Text :=
  Sql.transaction (() => Jobs.table.all.fetch.flatMap (job => (partsOf job.id).fetch.map .name))

--| It keeps any rule at all: every step is a read. The loop is one word, and
--| the proof doesn't say what it comes to.
theorem listingKeeps ∀ (rule: Shop → Prop) (shop: Shop) (way: Sql.Way) (before: rule shop):
    Sql.keeps rule shop way (Sql.outcome (() => listing)) :=
  Sql.Steps.keeps (Sql.Steps.transaction (now way kept => Sql.Steps.flatMap (job now way kept => byComputing))) before

--| The same reads with no transaction round them, after a look at the clock,
--| and with a read in a `match` whose query is made of an earlier answer.
def oldest (id: Nat): {Sql Shop, Fail, Clock, Throw Text} (Instant, List Text) :=
  let at := Clock.now ()
  match (jobById id).first.fetch with
    | None => Throw.throw "no job has that number"
    | Some job =>
      let sameBike := (Jobs.table.all |> .whereIs .bike job.bike).fetch
      (at, sameBike.flatMap (other => (partsOf other.id).fetch.map .name))

--| Other requests may change the shop between any two of these reads, and the
--| rule is kept.
theorem oldestKeeps ∀ (rule: Shop → Prop) (shop: Shop) (way: Sql.Way) (at: Instant) (id: Nat) (before: rule shop):
    Sql.keeps rule shop way (Sql.outcomeAt at (() => oldest id)) :=
  Sql.StepsWithClock.keeps
    (time now way kept =>
      match (jobById id).first.means way now with
        | None => .impossible
        | Some job => now way kept =>
          Sql.StepsWithClock.flatMapThen (other now way kept => byComputing) (all => byComputing))
    before

--| A loop that carries a total: what was spent on these jobs, one query each.
def spentOn (ids: List Nat): {Sql Shop, Fail, Throw Text} Nat := Sql.transaction (() =>
  ids.foldLeft 0 (total id =>
    match (jobById id).first.fetch with
      | None => Throw.throw "no job has that number"
      | Some job => total + job.spent))

--| One turn is given the total so far, whatever it is by then.
theorem spentOnKeeps ∀ (rule: Shop → Prop) (shop: Shop) (way: Sql.Way) (ids: List Nat) (before: rule shop):
    Sql.keeps rule shop way (Sql.outcome (() => spentOn ids)) :=
  Sql.Steps.keeps
    (Sql.Steps.transaction
      (Sql.Steps.foldLeft (total id now way kept =>
        match (jobById id).first.means way now with
          | None => .impossible
          | Some _ => byComputing)))
    before

--| The bikes of the jobs that are still there, and how many.
def bikesOf (ids: List Nat): {Sql Shop, Fail, Throw Text} (Nat, List Text) :=
  let bikes := ids.filterMap (id => (jobById id).first.fetch.map .bike)
  (bikes.length, bikes)

theorem bikesOfKeeps ∀ (rule: Shop → Prop) (shop: Shop) (way: Sql.Way) (ids: List Nat) (before: rule shop):
    Sql.keeps rule shop way (Sql.outcome (() => bikesOf ids)) :=
  Sql.Steps.keeps (Sql.Steps.filterMapThen (id now way kept => byComputing) (bikes => byComputing)) before

--| No job has had more spent on it than was quoted.
def Shop.WithinQuotes (shop: Shop): Prop := ∀ (job ∈ shop.jobs) => job.spent ≤ job.quoted

--| Takes the jobs with these numbers off the books, one write each.
def tidied (ids: List Nat): {Sql Shop, Fail, Throw Text} () := Sql.transaction (() =>
  ids.forEach (id =>
    match (Jobs.table.delete .id (Sql.is id)).save with
      | Ok _ => ()
      | Err _ => Throw.throw "a job could not be removed"))

theorem deletedWithin ∀ (shop after: Shop) (id: Nat) (before: shop.WithinQuotes)
    (done: (Jobs.table.delete .id (Sql.is id)).apply shop = Ok after):
    after.WithinQuotes :=
  rewrite (Jobs.table.delete .id (Sql.is id)).savedIs shop after done then
    (job member => before job (List.memFilter _ _ member).left)

--| A loop that writes: each turn keeps the rule in any shop that keeps it, so
--| the loop does.
theorem tidiedKeeps ∀ (shop: Shop) (way: Sql.Way) (ids: List Nat) (before: shop.WithinQuotes):
    Sql.keeps Shop.WithinQuotes shop way (Sql.outcome (() => tidied ids)) :=
  Sql.Steps.keeps
    (Sql.Steps.transaction
      (Sql.Steps.forEach (id now kept =>
        match ran: (Jobs.table.delete .id (Sql.is id)).apply now with
          | Ok after => (deletedWithin now after id kept ran, byComputing)
          | Err _ => .impossible)))
    before

--| Takes one job off the books, and counts it if it knows that it is gone.
def clear (gone id: Nat): {Sql Shop, Fail, Throw Text} Nat :=
  match Fail.toResult (() => (Jobs.table.delete .id (Sql.is id)).save) with
    | Ok (Ok _) => gone + 1
    | _ => gone

--| The same for each of these jobs, going on when the database fails on one.
--| `clear` is a definition of its own, and not a function written here,
--| because it catches a `Fail` (`Sql.StepsThroughFailures` says more).
def cleared (ids: List Nat): {Sql Shop, Fail, Throw Text} Nat := ids.foldLeft 0 clear

--| A write that fails may have been saved all the same, perhaps later, and the
--| loop goes on. So each turn asks for a pair: the write gone well, and what
--| the turn does if it failed, which here is nothing.
theorem clearedKeeps ∀ (shop: Shop) (way: Sql.Way) (why: Text) (ids: List Nat) (before: shop.WithinQuotes):
    Sql.keepsThroughFailures Shop.WithinQuotes shop way why (Sql.outcome (() => cleared ids)) :=
  Sql.StepsThroughFailures.keeps
    (Sql.Steps.foldLeft (gone id =>
      (
        (now kept =>
          match ran: (Jobs.table.delete .id (Sql.is id)).apply now with
            | Ok after => (deletedWithin now after id kept ran, byComputing)
            | Err _ => byComputing),
        why => byComputing
      )))
    before

--| `listing` when the database may fail it too: a failure ends it, so for each
--| read there is nothing more to say, `why => .impossible`.
theorem listingKeepsThroughFailures ∀ (rule: Shop → Prop) (shop: Shop) (way: Sql.Way) (why: Text) (before: rule shop):
    Sql.keepsThroughFailures rule shop way why (Sql.outcome (() => listing)) :=
  Sql.StepsThroughFailures.keeps
    (Sql.Steps.transaction (
      (now way kept => Sql.Steps.flatMap (job => ((now way kept => byComputing), why => .impossible))),
      why => .impossible
    ))
    before

--| Raises a job's quote by what is asked, from the quote it read.
def raise (job: Job) (by: Nat): Sql.Write Shop := Jobs.table.set [Sql.to .quoted (job.quoted + by)] .id (Sql.is job.id)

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
              Jobs.table.sameRow (.id) before.keyed was member (Sql.isSound .id job.id old isIt) byComputing byComputing
            let within := before.within job member
            rewrite same, theOne then arithmetic
          | (old, was, Inr (_, same)) => rewrite same then before.within old was),
    keyed = Sql.Table.setKeyed .id (Sql.is job.id) done
  }
