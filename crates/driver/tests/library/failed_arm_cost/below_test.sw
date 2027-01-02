-- A rule kept by a handler that reads three rows more after the test that was
-- changed: the handler tests `pieces > row.pieces + 1`, the proof
-- `pieces > row.pieces`. See failed_arm_cost.rs.
import Std (Fail, List, Nat, Option, Sql, Text, Throw)

@[sql]
type Stock = { id: Nat, pieces: Nat }

type House = { stock: List Stock }

def Stocks.table: Sql.Table House Stock := Sql.table .stock (key := .id)

def rowOf (id: Nat): Sql.Query House Stock := Stocks.table.all |> .whereIs .id id

def recount (id pieces: Nat): Sql.Write House := Stocks.table.set [Sql.to .pieces pieces] .id (Sql.is id)

--| Meant `row.pieces`: the mistake.
def taken (id pieces: Nat): {Sql House, Fail, Throw Text} () := Sql.transaction (() =>
  match (rowOf id).first.fetch with
    | None => Throw.throw "no such stock"
    | Some row =>
      if pieces > row.pieces + 1 then Throw.throw "too few"
      let Some second := (rowOf (row.id + 1)).first.fetch else Throw.throw "no second"
      let Some third := (rowOf (second.id + 1)).first.fetch else Throw.throw "no third"
      let Some fourth := (rowOf (third.id + 1)).first.fetch else Throw.throw "no fourth"
      match (recount id (row.pieces - pieces)).save with
        | Ok _ => ()
        | Err _ => Throw.throw "not saved")

def Small (house: House): Prop := house.stock.length ≤ 3

theorem recountSmall ∀ (id pieces: Nat) (house after: House)
    (before: Small house)
    (done: (recount id pieces).apply house = Ok after):
    Small after :=
  rewrite (recount id pieces).savedIs house after done then arithmetic [List.lengthMap house.stock _, before]

--| One that names a type, which a call of `sameAs` is given from its goal.
def Same (a: Type) (n: Nat): Prop := n = n

theorem sameAs ∀ (given: a) (n: Nat): Same a n := byComputing

theorem takenKeeps ∀ (house: House) (way: Sql.Way) (id pieces: Nat)
    (before: Small house)
    (some: 0 < id):
    Sql.keeps Small house way (Sql.outcome (() => taken id pieces)) :=
  let (closed, same) := Sql.Closed.aroundIs
  rewrite same then
    match (rowOf id).first.means way house with
      | None => before
      | Some row =>
        match pieces > row.pieces with
          | True => before
          | False =>
            match (rowOf (row.id + 1)).first.means way.asked house with
              | None => before
              | Some second =>
                match (rowOf (second.id + 1)).first.means way.asked.asked house with
                  | None => before
                  | Some third =>
                    match (rowOf (third.id + 1)).first.means way.asked.asked.asked house with
                      | None => before
                      | Some fourth =>
                        match done: (recount id (row.pieces - pieces)).apply house with
                          | Err _ => before
                          | Ok after => recountSmall id (row.pieces - pieces) house after before done
