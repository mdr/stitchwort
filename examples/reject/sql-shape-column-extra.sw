-- expect-error: E-NOT-A-RECORD
--| A table's shape given a column more than its function takes.
namespace SqlShapeColumnExtra

import Std (List, Nat, Sql, byComputing)

type Charge = { job: Nat, pence: Nat }
type Shop = { charges: List Charge }

def Charges.table: Sql.Table Shop Charge :=
  Sql.table "charges"
    (.charges)
    (Sql.Shape.of ((job pence: Nat) => { job, pence }) |> .with (.job) |> .with (.pence) |> .with (.pence))
    (whole := charge => byComputing)
    (key := (.job))
