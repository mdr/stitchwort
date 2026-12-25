-- expect-error: E-CASES-BUDGET
-- `Sql.OnlyReads` said of a handler that writes. The line that proves it of a
-- handler that only reads can't, and the error shows why before it says that
-- `cases` went over its budget: the part left open is the rule, asked of the
-- database as the write leaves it. Such a handler has a proof of `Sql.keeps`
-- instead, for a rule of its own (examples/accept/sql-keeps.sw).
import Std (Fail, List, Nat, Sql, Text, Throw)

@[sql]
type Courier = { id: Nat, name: Text }

type Depot = { couriers: List Courier }

def Couriers.table: Sql.Table Depot Courier := Sql.table .couriers (key := .id)

def rename (id: Nat) (name: Text): {Sql Depot, Fail, Throw Text} Text := Sql.transaction (() =>
  match (Couriers.table.all |> .whereIs .id id).first.fetch with
    | None => Throw.throw "nobody has that number"
    | Some courier =>
      match (Couriers.table.set [Sql.to .name name] .id (Sql.is id)).save with
        | Ok _ => courier.name
        | Err _ => Throw.throw "refused")

theorem renameReads ∀ (id: Nat) (name: Text): Sql.OnlyReads (() => rename id name) :=
  rule => cases then Sql.Steps.transaction cases
