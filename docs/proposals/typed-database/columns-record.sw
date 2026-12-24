-- Experiment for typed-database.md, design C: one record declaration read
-- two ways, as a row (`ParcelOf Option`) and as its columns (`ParcelOf Expr`).
namespace Probe

import Std (List, Nat, Option, Text)

type Expr (a: Type) = { sql: Text }
type Id (a: Type) = new a

type ParcelOf (f: Type → Type) = { owner: f Text, grams: f Nat }

def Parcels.columns: ParcelOf Expr := { owner = { sql = "owner" }, grams = { sql = "grams" } }
def tea: ParcelOf Option := { owner = Some "ada", grams = None }

test "columns" := Parcels.columns.grams.sql == "grams"
