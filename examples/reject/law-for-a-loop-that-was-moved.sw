-- expect-error: E-TYPE-MISMATCH
-- A law of the library's about a loop, used for a program that lacks one of the
-- law's abilities (`Throw`) and so is moved to them. Nothing of the law is known
-- yet where the function given to it is checked, which then fits nothing: the
-- message names the move all the same, and not the function (SW-8730).
-- `written`, whose program names `Throw r`, checks.
import Std (Fail, List, Nat, Sql, Text, Throw)

@[sql]
type Refund = { id: Text, pence: Nat }

type Desk = { refunds: List Refund }

def Refunds.table: Sql.Table Desk Refund := Sql.table .refunds (key := .id)

def put (refund: Refund): {Sql Desk, Fail, Throw r} () := match (Refunds.table.insertOrChange refund).save with
  | Ok _ => ()
  | Err _ => ()

def store (refunds: List Refund): {Sql Desk, Fail} () := Throw.never (() => refunds.forEach put)

def storeAll (refunds: List Refund): {Sql Desk, Fail, Throw r} () := refunds.forEach put

def storeUnnamed (refunds: List Refund): {Sql Desk, Fail} () := refunds.forEach (refund =>
  match (Refunds.table.insertOrChange refund).save with
    | Ok _ => ()
    | Err _ => ())

theorem written ∀ [r: Type] (rule: Desk → Prop)
    (keeps: ∀ (refund: Refund) => (Refunds.table.insertOrChange refund).Keeps rule) (refunds: List Refund):
    Sql.Steps [r := r] rule (() => storeAll refunds) :=
  Sql.Steps.forEach (refund now kept => (keeps refund).step kept (saved := byComputing) (refused := _ => byComputing))

theorem never ∀ [r: Type] (rule: Desk → Prop)
    (keeps: ∀ (refund: Refund) => (Refunds.table.insertOrChange refund).Keeps rule) (refunds: List Refund):
    Sql.Steps [r := r] rule (() => store refunds) :=
  Sql.Steps.never
    (Sql.Steps.forEach (refund now kept =>
      (keeps refund).step kept (saved := byComputing) (refused := _ => byComputing)))

theorem moved ∀ [r: Type] (rule: Desk → Prop)
    (keeps: ∀ (refund: Refund) => (Refunds.table.insertOrChange refund).Keeps rule) (refunds: List Refund):
    Sql.Steps [r := r] rule (() => storeUnnamed refunds) :=
  Sql.Steps.forEach (refund now kept => (keeps refund).step kept (saved := byComputing) (refused := _ => byComputing))
