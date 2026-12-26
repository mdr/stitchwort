-- What a write of `Invoices` comes to takes over 2,000,000 steps to compute:
-- the table has ten columns, a unique pair and three references, and each
-- multiplies it. `match saved: (patchTo …).apply agency` finds it all the
-- same: as it is written, in the goal with only the calls on the way to it
-- opened. It used to be looked for as written in the goal computed in full,
-- which can't show it so, and the arms then had the goal unchanged. With six
-- columns the same proof checked. (docs/guide, chapter 15; SW-8550)
import Std (auto, Bool, Date, Fail, List, Nat, Option, Result, Sql, Text, Throw)

@[sql]
type Customer = { id: Nat, name: Text }

@[sql]
type Invoice = {
  id: Nat,
  customer: Nat,
  day: Date,
  due: Option Date,
  note: Option Text,
  reference: Option Text,
  total: Nat,
  overdue: Bool,
  year: Option Nat,
  number: Option Nat
}

@[sql]
type Line = { id: Nat, invoice: Nat, position: Nat, text: Text }

@[sql]
type Payment = {
  id: Nat,
  invoice: Nat,
  reference: Text,
  amount: Nat,
  day: Date
}

type Agency = {
  customers: List Customer,
  invoices: List Invoice,
  lines: List Line,
  payments: List Payment
}

def Agency.customerOf: Sql.Link Agency Invoice Customer := Sql.link .invoices .customer (to := .customers) (key := .id)
def Agency.lineOf: Sql.Link Agency Line Invoice := Sql.link .lines .invoice (to := .invoices) (key := .id)
def Agency.paymentOf: Sql.Link Agency Payment Invoice := Sql.link .payments .invoice (to := .invoices) (key := .id)

def Invoices.table: Sql.Table Agency Invoice :=
  Sql.table .invoices (key := .id)
    |> .withMade .id
    |> .withUniqueAll (.year, .number)
    |> .refersBy Agency.customerOf
    |> .referredToBy Agency.lineOf
    |> .referredToBy Agency.paymentOf

def invoiceById (id: Nat): Sql.Query Agency Invoice := Invoices.table.all |> .whereIs .id id

def patchTo (invoice: Invoice) (due: Option Date): Sql.Write Agency :=
  Invoices.table.set [Sql.to .due due] .id (Sql.is invoice.id)

def patched (id: Nat) (due: Option Date) (): {Sql Agency, Fail, Throw Text} () := Sql.transaction (() =>
  let Some invoice := (invoiceById id).first.fetch else Throw.throw "none"
  match (patchTo invoice due).save with
    | Err _ => Throw.throw "no"
    | Ok _ => ())

theorem invoicesKeep: Invoices.table.Keeps Invoices.table.Enforced := _ _ _ _ => auto

theorem patchedKeeps ∀ (agency: Agency) (way: Sql.Way) (id: Nat)
    (due: Option Date) (before: Invoices.table.Enforced agency):
    Sql.keeps Invoices.table.Enforced agency way (Sql.outcome (patched id due)) :=
  let (closed, same) := Sql.Closed.aroundIs
  rewrite same then
    match found: (invoiceById id).first.means way agency with
      | None => before
      | Some invoice =>
        match saved: (patchTo invoice due).apply agency with
          | Err _ => before
          | Ok after => invoicesKeep.set before saved
