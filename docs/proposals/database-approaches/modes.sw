-- database-approaches.md: one record read several ways, declared over a
-- type function (`ParcelOf f`), as ScalaSql and rel8 do. It checks today,
-- with no mark. What follows the tests was refused; the messages are in
-- other-mistakes.sw.txt.
--
--   $ stitchwort test modes.sw
namespace Probe

import Std (List, Nat, Option, Text)

type Same (a: Type) = a
type Expr (a: Type) = { sql: Text }

type ParcelOf (f: Type → Type) = {
  owner: f Text,
  grams: f Nat,
  courier: f (Option Nat)
}

type Parcel = ParcelOf Same

def Parcels.columns: ParcelOf Expr :=
  { owner = { sql = "parcels.owner" }, grams = { sql = "parcels.grams" }, courier = { sql = "parcels.courier" } }

def tea: Parcel := { owner = "ada", grams = 1200, courier = None }

def Expr.atLeast (column: Expr Nat) (least: Nat): Text := "${column.sql} >= ${least}"

test "a row's field is a plain value" := tea.grams + 1 == 1201
test "the same field name is a column" := Parcels.columns.grams.atLeast 100 == "parcels.grams >= 100"
