-- A table's columns make the whole row, and the proof isn't written: it is
-- found by computing, or given in brackets where computing isn't enough.
namespace SqlTableWhole

import Std (Bool, List, Nat, Sql, Text, byComputing)

type Job = { id: Nat, bike: Text, owner: Text, done: Bool }
type Shop = { jobs: List Job }

--| The columns' types are known only from the row's fields.
def found: Sql.Table Shop Job :=
  Sql.table "jobs"
    (.jobs)
    (Sql.Shape.of (id bike owner done => { id, bike, owner, done })
      |> .with (.id)
      |> .with (.bike)
      |> .with (.owner)
      |> .with (.done))
    (key := (.id))

--| The same, with more said of the table after it.
def piped: Sql.Table Shop Job :=
  Sql.table "jobs"
    (.jobs)
    (Sql.Shape.of ((id: Nat) (bike owner: Text) (done: Bool) => { id, bike, owner, done })
      |> .with (.id)
      |> .with (.bike)
      |> .with (.owner)
      |> .with (.done))
    (key := (.id))
    |> .withMade (.id)

--| Written by hand, as any automatic argument may be.
def byHand: Sql.Table Shop Job :=
  Sql.table "jobs"
    (.jobs)
    (Sql.Shape.of (id bike owner done => { id, bike, owner, done })
      |> .with (.id)
      |> .with (.bike)
      |> .with (.owner)
      |> .with (.done))
    [whole := { same = job => byComputing }]
    (key := (.id))

def make (id: Nat) (bike owner: Text) (done: Bool): Job :=
  if done then { id, bike, owner, done = True } else { id, bike, owner, done = False }

theorem madeWhole ∀ (job: Job): make job.id job.bike job.owner job.done = job := match job with
  | { done = True, .. } => byComputing
  | { done = False, .. } => byComputing

--| Computing stops at the `if`, so the proof is given.
def branching: Sql.Table Shop Job :=
  Sql.table "jobs"
    (.jobs)
    (Sql.Shape.of make |> .with (.id) |> .with (.bike) |> .with (.owner) |> .with (.done))
    [whole := { same = madeWhole }]
    (key := (.id))

test "the columns are the row's" :=
  [found, piped, byHand, branching].map (.shape.fields.map .name) == List.replicate 4 ["id", "bike", "owner", "done"]
