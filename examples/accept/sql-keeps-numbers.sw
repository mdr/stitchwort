-- Two adds in one transaction, whose numbers the database makes. A theorem
-- about every `way` is about every pair of numbers it may make: one handler
-- keeps its rule whichever they are, and one that keeps it only for some
-- numbers is shown to break it. Before SW-8182 the model made the second
-- number twice the first, always, and `watcher` was proved to keep the rule.
import Std (Bool, Fail, List, Nat, Option, Result, Sql, Text, Throw)
import Std.Sql.Way (Kept, Reversed)

type Job = { id: Nat, pence: Nat }
type Shop = { jobs: List Job }

def Jobs.table: Sql.Table Shop Job :=
  Sql.table "jobs"
    (.jobs)
    (Sql.Shape.of (id pence => { id, pence }) |> .with (.id) |> .with (.pence))
    (whole := job => byComputing)
    (key := (.id))
    |> .withMade (.id)

def job (pence: Nat): Sql.Add Shop := Jobs.table.add (id => { id, pence })

--| No job is done for nothing.
def Shop.Priced (shop: Shop): Prop := ∀ (job ∈ shop.jobs) => job.pence ≠ 0

--| A job that costs something keeps the rule, whatever number it is given.
theorem jobPriced ∀ (shop after: Shop) (pence id: Nat) (before: shop.Priced)
    (some: pence ≠ 0) (allowed: (job pence).Allows shop (Ok (id, after))):
    after.Priced :=
  rewrite (job pence).savedIs shop id after allowed then
    (one member =>
      match member with
        | Inl new => rewrite <- new then some
        | Inr old => before one old)

--| Books two jobs, both or neither, and answers their numbers.
def bookedTwo: {Sql Shop, Fail, Throw Text} (Nat, Nat) := Sql.transaction (() =>
  match (job 40).save with
    | Err _ => Throw.throw "the first was refused"
    | Ok first =>
      match (job 60).save with
        | Err _ => Throw.throw "the second was refused"
        | Ok second => (first, second))

--| The first add is answered `way`, and the second `way.next`.
theorem bookedTwoKeeps ∀ (shop: Shop) (way: Sql.Way) (before: shop.Priced):
    Sql.keeps Shop.Priced shop way (() => Fail.toResult (() => Throw.toResult (() => bookedTwo))) :=
  match Sql.Closed.aroundIs with
    | Witness closed same =>
      rewrite same then
        match one: (job 40).onModel way shop with
          | Err _ => before
          | Ok (first, middle) =>
            match two: (job 60).onModel way.next middle with
              | Err _ => before
              | Ok (second, after) =>
                let oneKept :=
                  jobPriced shop middle 40 first before (cases) (Sql.Add.onModelSaved _ way shop middle first one)
                jobPriced middle after 60 second oneKept
                  (cases)
                  (Sql.Add.onModelSaved _ way.next middle after second two)

--| WRONG: books two jobs for nothing, and takes them back only if the
--| second number is twice the first.
def watcher: {Sql Shop, Fail, Throw Text} Text := Sql.transaction (() =>
  match (job 0).save with
    | Err _ => Throw.throw "refused"
    | Ok first =>
      match (job 0).save with
        | Err _ => Throw.throw "refused"
        | Ok second => if second == first + first then Throw.throw "taken back" else "kept")

--| The database may number the two jobs 3 and 4.
theorem watcherBreaks: ¬(Sql.keeps Shop.Priced { jobs = [] } { reversed = False, numbers = [3, 4] } (() =>
      Fail.toResult (() => Throw.toResult (() => watcher)))) :=
  match Sql.Closed.aroundIs with
    | Witness closed same => rewrite same then (kept => kept { id = 4, pence = 0 } (Inl byComputing) byComputing)

def served (way: Sql.Way): (Shop, Result (Result Text Text) Text) :=
  Sql.onModel { jobs = [] } way (() => Fail.toResult (() => Throw.toResult (() => watcher)))

test "a test with the model's own numbers doesn't see it, either way round, and one that names some does" :=
  (served Kept).snd == Ok (Err "taken back")
    ∧ (served Reversed).snd == Ok (Err "taken back")
    ∧ served { reversed = False, numbers = [3, 4] }
      == ({ jobs = [{ id = 4, pence = 0 }, { id = 3, pence = 0 }] }, Ok (Ok "kept"))
