-- expect-error: E-AUTO-NONE
--| A shape that makes the row by an `if`: computing stops there, and the
--| error says what at.
namespace SqlTableNotComputed

import Std (Bool, List, Nat, Sql)

type Job = { id: Nat, done: Bool }
type Shop = { jobs: List Job }

def Jobs.table: Sql.Table Shop Job :=
  Sql.table .jobs
    (key := .id)
    [columns := Sql.Shape.of ((id: Nat) (done: Bool) => if id == 0 then { id, done = False } else { id, done })
      |> .with (.id)
      |> .with (.done)
      |> .columns]
