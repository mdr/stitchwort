-- The orders in which a database may give rows that nothing orders: three
-- handlers that lean on one, and a proof that each breaks its rule (SW-8317).
-- PostgreSQL breaks all three with this library's own SQL:
-- docs/reviews/SW-8317. The last theorem is the read that can be relied on.
import Std (Bool, Fail, List, Nat, Option, Result, Sql, Text, Throw)
import Std.Sql.Way (Kept)

@[sql]
type Job = { id: Nat, opened: Nat, tries: Nat }

type Shop = { jobs: List Job }

def Jobs.table: Sql.Table Shop Job := Sql.table .jobs (key := .id)

def all: Sql.Query Shop Job := Jobs.table.all

--| Three jobs opened at the same moment.
def three: Shop :=
  { jobs = [{ id = 1, opened = 9, tries = 0 }, { id = 2, opened = 9, tries = 0 }, { id = 3, opened = 9, tries = 0 }] }

--| The job opened first, whichever that is where several are tied.
def oldest: Sql.Reading Shop (Option Job) := all.orderBy .opened |> .first

--| WRONG of one job in particular: takes the oldest off the list, which may
--| be any of those opened at the same moment.
def takeOldest: {Sql Shop, Fail, Throw Text} Nat := Sql.transaction (() =>
  match oldest.fetch with
    | None => Throw.throw "no job"
    | Some job =>
      match (Jobs.table.delete .id (Sql.is job.id)).save with
        | Ok _ => job.id
        | Err _ => Throw.throw "still used")

--| Job 2 is on the list.
def Shop.HasTwo (shop: Shop): Prop := shop.jobs.any (job => job.id == 2) = True

--| Neither the first of the three nor the last is job 2, but a database may
--| put it first.
theorem takeBreaks: ¬(Sql.keeps Shop.HasTwo three (Kept.picking [1]) (Sql.outcome (() => takeOldest))) :=
  match Sql.Closed.aroundIs with | Witness closed same => rewrite same then (kept => cases)

--| WRONG if it takes the two for one job: the oldest twice, with a write
--| between that changes neither the order asked for nor which jobs there are.
def oldestTwice: {Sql Shop, Fail, Throw Text} (Nat, Nat) := Sql.transaction (() =>
  match oldest.fetch with
    | None => Throw.throw "no job"
    | Some job =>
      match (Jobs.table.set [Sql.to .tries 1] .id (Sql.is job.id)).save with
        | Err _ => Throw.throw "refused"
        | Ok _ =>
          match oldest.fetch with
            | None => Throw.throw "no job"
            | Some again => (job.id, again.id))

--| WRONG in the same way, with nothing between the two reads.
def twoReads: {Sql Shop, Fail, Throw Text} (Nat, Nat) := Sql.transaction (() =>
  match all.first.fetch, (all.where .id (Sql.atLeast 1)).first.fetch with
    | Some one, Some other => (one.id, other.id)
    | _, _ => Throw.throw "no job")

--| Where two numbers were answered, they are the same.
def alike (left: Shop) (answer: Result (Result (Nat, Nat) Text) Text): Prop := match answer with
  | Ok (Ok (first, second)) => first = second
  | _ => Unit

--| `orders` has an order for each read: the first read finds job 1 first, and
--| the second job 2.
theorem twiceDiffers: ¬(Sql.keepsAnswering Shop.HasTwo alike three
      { Kept | orders = [[0], [1]] }
      (Sql.outcome (() => oldestTwice))) :=
  match Sql.Closed.aroundIs with | Witness closed same => rewrite same then ((left, alike) => cases)

theorem readsDiffer: ¬(Sql.keepsAnswering Shop.HasTwo alike three
      { Kept | orders = [[1], [0]] }
      (Sql.outcome (() => twoReads))) :=
  match Sql.Closed.aroundIs with | Witness closed same => rewrite same then ((left, alike) => cases)

def jobById (id: Nat): Sql.Query Shop Job := all.whereIs .id id

--| A job by its number, twice.
def sameTwice (id: Nat): {Sql Shop, Fail, Throw Text} (Nat, Nat) := Sql.transaction (() =>
  match (jobById id).first.fetch, (jobById id).first.fetch with
    | Some one, Some other => (one.tries, other.tries)
    | _, _ => Throw.throw "no job")

--| The same row read twice by its key is the same row, whichever way: the
--| second read is answered `way.asked`, and `firstByKey` makes it the first.
--| It takes a rule that says the numbers are keys, which a database keeps.
theorem sameTwiceAlike ∀ (shop: Shop) (way: Sql.Way) (id: Nat) (keyed: Jobs.table.Keyed shop):
    Sql.keepsAnswering Jobs.table.Keyed alike shop way (Sql.outcome (() => sameTwice id)) :=
  match Sql.Closed.aroundIs with
    | Witness closed same =>
      rewrite same then
        match found: (jobById id).first.means way shop with
          | None => (keyed, byComputing)
          | Some job =>
            rewrite Jobs.table.firstByKey .id id way.asked way shop keyed byComputing, found then (keyed, byComputing)
