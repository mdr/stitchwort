-- expect-error: E-AUTO-NONE
--| The record form of a table, with two columns of one type in the wrong
--| order: the same error as `Sql.table` gives.
namespace SqlTableRecordSwapped

import Std (Bool, List, Nat, Sql, Text)

type Job = { id: Nat, bike: Text, owner: Text, done: Bool }
type Shop = { jobs: List Job }

def Jobs.table: Sql.Table Shop Job := {
  name = "jobs",
  shape = Sql.Shape.of ((id: Nat) (bike owner: Text) (done: Bool) => { id, bike, owner, done })
    |> .with (.id)
    |> .with (.owner)
    |> .with (.bike)
    |> .with (.done),
  key = Sql.unique (.id),
  rows = .jobs,
  put = shop rows => { shop | jobs = rows },
  stored = shop rows => byComputing
}
