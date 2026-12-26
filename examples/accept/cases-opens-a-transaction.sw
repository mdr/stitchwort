-- `cases` goes into a transaction by itself. `Sql.transaction` is made in the
-- home of the abstract `Sql.Closed`, so nothing outside computes through it;
-- `cases` finds there the theorem that says what every transaction is,
-- `Sql.Closed.aroundIs`, and rewrites with it (SW-8487).
import Std (Bool, Fail, List, Nat, Option, Sql, Text, Throw)

@[sql]
type Job = { id: Nat, bike: Text, done: Bool }

type Shop = { jobs: List Job }

def Jobs.table: Sql.Table Shop Job := Sql.table .jobs (key := .id)

def jobById (id: Nat): Sql.Query Shop Job := Jobs.table.all.whereIs .id id

def bikeOf (id: Nat): {Sql Shop, Fail, Throw Text} Text := Sql.transaction (() =>
  match (jobById id).first.fetch with
    | None => Throw.throw "no such job"
    | Some job => job.bike)

theorem bikeOfKeeps ∀ (rule: Shop → Prop) (shop: Shop) (way: Sql.Way) (id: Nat) (before: rule shop):
    Sql.keeps rule shop way (Sql.outcome (() => bikeOf id)) :=
  cases

--| By hand, for a proof that says something of `closed`, or that isn't by `cases`.
theorem bikeOfKeepsByHand ∀ (rule: Shop → Prop) (shop: Shop) (way: Sql.Way) (id: Nat) (before: rule shop):
    Sql.keeps rule shop way (Sql.outcome (() => bikeOf id)) :=
  let (closed, same) := Sql.Closed.aroundIs
  rewrite same then cases

--| One transaction inside another.
def bikeAgain (id: Nat): {Sql Shop, Fail, Throw Text} Text := Sql.transaction (() => bikeOf id)

theorem bikeAgainKeeps ∀ (rule: Shop → Prop) (shop: Shop) (way: Sql.Way) (id: Nat) (before: rule shop):
    Sql.keeps rule shop way (Sql.outcome (() => bikeAgain id)) :=
  cases
