-- expect-error: E-NOT-A-FIELD
--| A table's shape that leaves out its last two columns: the error is at
--| the shape and names them, not at the key.
namespace SqlShapeColumnMissing

import Std (Bool, List, Nat, Sql, Text, byComputing)

type Job = { id: Nat, bike: Text, owner: Text, done: Bool }
type Shop = { jobs: List Job }

def Jobs.table: Sql.Table Shop Job :=
  Sql.table "jobs"
    (.jobs)
    (Sql.Shape.of ((id: Nat) (bike owner: Text) (done: Bool) => { id, bike, owner, done })
      |> .with (.id)
      |> .with (.bike))
    (whole := job => byComputing)
    (key := (.id))
    |> .withMade (.id)
