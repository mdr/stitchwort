-- A table's columns make the whole row, and the proof isn't written: it is
-- found by computing, or given in brackets where computing isn't enough.
namespace SqlTableWhole

import Std (Bool, FieldOf, List, Nat, Sql, Text, byComputing)

type Job = { id: Nat, bike: Text, owner: Text, done: Bool }
type Shop = { jobs: List Job }

--| The columns' types are known only from the row's fields.
def found: Sql.Table Shop Job :=
  Sql.table .jobs
    (key := .id)
    [columns := Sql.Shape.of (id bike owner done => { id, bike, owner, done })
      |> .with (.id)
      |> .with (.bike)
      |> .with (.owner)
      |> .with (.done)
      |> .columns]

--| The same, with more said of the table after it.
def piped: Sql.Table Shop Job :=
  Sql.table .jobs
    (key := .id)
    [columns := Sql.Shape.of ((id: Nat) (bike owner: Text) (done: Bool) => { id, bike, owner, done })
      |> .with (.id)
      |> .with (.bike)
      |> .with (.owner)
      |> .with (.done)
      |> .columns]
    |> .withMade .id

--| Written by hand, as any automatic argument may be.
def byHand: Sql.Table Shop Job :=
  Sql.table .jobs
    (key := .id)
    [columns := Sql.Shape.of (id bike owner done => { id, bike, owner, done })
      |> .with (.id)
      |> .with (.bike)
      |> .with (.owner)
      |> .with (.done)
      |> .columns [whole := { same = job => byComputing }]]

def make (id: Nat) (bike owner: Text) (done: Bool): Job :=
  if done then { id, bike, owner, done = True } else { id, bike, owner, done = False }

theorem madeWhole ∀ (job: Job): make job.id job.bike job.owner job.done = job := match job with
  | { done = True, .. } => byComputing
  | { done = False, .. } => byComputing

--| Computing stops at the `if`, so the proof is given.
def branching: Sql.Table Shop Job :=
  Sql.table .jobs
    (key := .id)
    [columns := Sql.Shape.of make
      |> .with (.id)
      |> .with (.bike)
      |> .with (.owner)
      |> .with (.done)
      |> .columns [whole := { same = madeWhole }]]

--| The record itself, which leaves the proof out too.
def inFull: Sql.Table Shop Job := {
  name = "jobs",
  shape = Sql.Shape.of (id bike owner done => { id, bike, owner, done })
    |> .with (.id)
    |> .with (.bike)
    |> .with (.owner)
    |> .with (.done),
  key = Sql.unique (.id),
  rows = .jobs,
  put = shop rows => { shop | jobs = rows },
  stored = shop rows => byComputing
}

--| Its proof given, where computing isn't enough.
def branchingInFull: Sql.Table Shop Job := {
  name = "jobs",
  shape = Sql.Shape.of make |> .with (.id) |> .with (.bike) |> .with (.owner) |> .with (.done),
  whole = { same = madeWhole },
  key = Sql.unique (.id),
  rows = .jobs,
  put = shop rows => { shop | jobs = rows },
  stored = shop rows => byComputing
}

test "the columns are the row's" :=
  [found, piped, byHand, branching, inFull, branchingInFull].map (.shape.fields.map .name)
    == List.replicate 6 ["id", "bike", "owner", "done"]

--| A column by hand may have another name than its field.
def renamed: Sql.Table Shop Job :=
  Sql.table .jobs
    (key := .id)
    [columns := Sql.Shape.of (id bike owner done => { id, bike, owner, done })
      |> .with .id
      |> .withColumn { Sql.column (.bike: FieldOf Job Text) | name = "bike_name" }
      |> .with .owner
      |> .with .done
      |> .columns]

test "a column called otherwise than its field is a fault, which a table without one has none of" :=
  renamed.misnamed.length == 1 ∧ found.misnamed == []
