-- A handler that reads one row twice in a transaction, with nothing written to
-- the row's table between: both reads give the same row, whatever `way` each
-- is answered (SW-8488). `Sql.Table.readAgain` says so of any table and its
-- key, and it needs a rule that has the table `Keyed`.
import Std (Fail, List, Nat, Option, Result, Sql, Text, Throw, byDecision)

@[sql]
type Job = { id: Nat, tries: Nat }
@[sql]
type Note = { id: Nat, job: Nat }
type Shop = { jobs: List Job, notes: List Note }

def Jobs.table: Sql.Table Shop Job := Sql.table .jobs (key := .id)
def Notes.table: Sql.Table Shop Note := Sql.table .notes (key := .id) |> .withMade .id

def jobById (id: Nat): Sql.Query Shop Job := Jobs.table.all |> .whereIs .id id
def noteOf (job: Nat): Sql.Add Shop := Notes.table.add (id => { id, job })

def twice (id: Nat): {Sql Shop, Fail, Throw Text} (Nat, Nat) := Sql.transaction (() =>
  let Some first := (jobById id).first.fetch else Throw.throw "no job"
  let Some second := (jobById id).first.fetch else Throw.throw "gone"
  (first.tries, second.tries))

--| The job wasn't gone at the second read, and had as many tries.
def alike (left: Shop) (answer: Result (Result (Nat, Nat) Text) Text): Prop := match answer with
  | Ok (Ok (first, second)) => first = second
  | Ok (Err why) => why ≠ "gone"
  | _ => Unit

--| Below the first read, the second is a rewrite.
theorem twiceAlike ∀ (shop: Shop) (way: Sql.Way) (id: Nat) (keyed: Jobs.table.Keyed shop):
    Sql.keepsAnswering Jobs.table.Keyed alike shop way (Sql.outcome (() => twice id)) :=
  let (closed, same) := Sql.Closed.aroundIs
  rewrite same then
    match found: (jobById id).first.means way shop with
      | None => (keyed, byDecision)
      | Some job => rewrite Sql.Table.readAgain keyed found then (keyed, byComputing)

--| With the fact about the two reads in scope, `cases` has no arm left for a
--| job that is gone, or for another job.
theorem twiceByCases ∀ (shop: Shop) (way: Sql.Way) (id: Nat) (keyed: Jobs.table.Keyed shop):
    Sql.keepsAnswering Jobs.table.Keyed alike shop way (Sql.outcome (() => twice id)) :=
  let (closed, same) := Sql.Closed.aroundIs
  let first := (jobById id).first.means way shop
  let second := (jobById id).first.means way.asked shop
  let again: second = first := Sql.Table.readAgain keyed byComputing
  rewrite same then cases first, second then (keyed, byDecision)

--| The same with a write between, of another table.
def noted (id: Nat): {Sql Shop, Fail, Throw Text} (Nat, Nat) := Sql.transaction (() =>
  let Some first := (jobById id).first.fetch else Throw.throw "no job"
  match (noteOf id).save with
    | Err _ => Throw.throw "refused"
    | Ok _ =>
      let Some second := (jobById id).first.fetch else Throw.throw "gone"
      (first.tries, second.tries))

--| The shop after the write is known by a proof only. That its jobs are the same
--| is in scope, `jobs`, and `readAgain` finds it.
theorem notedAlike ∀ (shop: Shop) (way: Sql.Way) (id: Nat) (keyed: Jobs.table.Keyed shop):
    Sql.keepsAnswering Jobs.table.Keyed alike shop way (Sql.outcome (() => noted id)) :=
  let (closed, same) := Sql.Closed.aroundIs
  rewrite same then
    match found: (jobById id).first.means way shop with
      | None => (keyed, byDecision)
      | Some job =>
        match ran: (noteOf id).onModel way.asked shop with
          | Err _ => (keyed, byDecision)
          | Ok (key, after) =>
            let jobs: after.jobs = shop.jobs :=
              rewrite (noteOf id).savedIs shop key after (Sql.Add.onModelSaved _ _ shop after key ran)
            let kept: Jobs.table.Keyed after := rewrite jobs then keyed
            rewrite Sql.Table.readAgain keyed found then (kept, byComputing)
