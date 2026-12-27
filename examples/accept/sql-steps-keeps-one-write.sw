-- `steps.keeps before` for a handler that saves one write: its first step
-- computes, so what the two types compute to doesn't say what `service` is,
-- and their arguments do.
import Std (Fail, Http, Int, List, Nat, Option, Result, Sql, Throw, byComputing)
import Std.Http (ApiError, Response, Status)

@[sql]
type Stock = { id: Nat, pieces: Nat }
type House = { stock: List Stock }
def Stocks.table: Sql.Table House Stock := Sql.table .stock (key := .id)
def recount (id pieces: Nat): Sql.Write House := Stocks.table.set [Sql.to .pieces pieces] .id (Sql.is id)

def answered: Result () Sql.Clash → {Throw ApiError} Response
  | Ok _ => Http.noContent
  | Err _ => Http.refuse Status.conflict "not_saved" "it could not be saved"

def counted (id pieces: Nat): {Sql House, Fail, Throw ApiError} Response := answered (recount id pieces).save

def Any (house: House): Prop := 0 ≤ house.stock.length

theorem recountKeeps ∀ (id pieces: Nat): (recount id pieces).Keeps Any := _ _ _ _ => byComputing

theorem countedSteps ∀ (id pieces: Nat): Sql.Steps Any (() => counted id pieces) := now kept =>
  (recountKeeps id pieces).step kept (saved := byComputing) (refused := _ => .impossible)

theorem countedKeeps ∀ (house: House) (way: Sql.Way) (id pieces: Nat)
    (before: Any house):
    Sql.keeps Any house way (Sql.outcome (() => counted id pieces)) :=
  (countedSteps id pieces).keeps before

theorem countedKeepsSo ∀ (house: House) (way: Sql.Way) (id pieces: Nat)
    (before: Any house):
    Sql.keeps Any house way (Sql.outcome (() => counted id pieces)) :=
  Sql.Steps.keeps (countedSteps id pieces) before
