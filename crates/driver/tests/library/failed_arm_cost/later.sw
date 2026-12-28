-- A rule kept by a handler, with one mistake: the handler tests
-- `pieces > row.pieces + 1`, the proof `pieces > row.pieces`, as the handler
-- did before somebody changed it. One test comes before it and four after.
-- See failed_arm_cost.rs.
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
      if pieces ≥ most then Throw.throw "too many"
      if pieces > row.pieces + 1 then Throw.throw "too few"
      if pieces ≥ most + 1 then Throw.throw "too many"
      if pieces ≥ most + 2 then Throw.throw "too many"
      if pieces ≥ most + 3 then Throw.throw "too many"
      if pieces ≥ most + 4 then Throw.throw "too many"
      match (recount id (row.pieces - pieces)).save with
        | Ok _ => ()
        | Err _ => Throw.throw "not saved")

def most: Nat := 3

def Small (house: House): Prop := house.stock.length ≤ 3

theorem recountSmall ∀ (id pieces: Nat) (house after: House)
    (before: Small house)
    (done: (recount id pieces).apply house = Ok after):
    Small after :=
  rewrite (recount id pieces).savedIs house after done then arithmetic [List.lengthMap house.stock _, before]

theorem takenKeeps ∀ (house: House) (way: Sql.Way) (id pieces: Nat)
    (before: Small house):
    Sql.keeps Small house way (Sql.outcome (() => taken id pieces)) :=
  let (closed, same) := Sql.Closed.aroundIs
  rewrite same then
    match (rowOf id).first.means way house with
      | None => before
      | Some row =>
        match few0: pieces ≥ most with
          | True => before
          | False =>
            match pieces > row.pieces with
              | True => before
              | False =>
                match few1: pieces ≥ most + 1 with
                  | True => before
                  | False =>
                    match few2: pieces ≥ most + 2 with
                      | True => before
                      | False =>
                        match few3: pieces ≥ most + 3 with
                          | True => before
                          | False =>
                            match few4: pieces ≥ most + 4 with
                              | True => before
                              | False =>
                                match done: (recount id (row.pieces - pieces)).apply house with
                                  | Err _ => before
                                  | Ok after => recountSmall id (row.pieces - pieces) house after before done
