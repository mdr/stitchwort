-- What is left to pay of each invoice, worked out by the database from two
-- columns, and from a column and a sum over another table.
import Std (Int, List, Nat, Option, Sql)

-- `discount` is null where there is none.
@[sql]
type Invoice = { id: Nat, total: Nat, paid: Nat, discount: Option Nat }

@[sql]
type Payment = { id: Nat, invoice: Nat, amount: Nat }

type Books = { invoices: List Invoice, payments: List Payment }

def Books.paymentOf: Sql.Link Books Payment Invoice := Sql.link .payments .invoice (to := .invoices) (key := .id)

def Invoices.table: Sql.Table Books Invoice := Sql.table .invoices (key := .id) |> .referredToBy Books.paymentOf

def Payments.table: Sql.Table Books Payment := Sql.table .payments (key := .id) |> .refersBy Books.paymentOf

--| What is left of the total, below nothing where too much was paid.
def left: Sql.Expr Invoice Int := (Sql.the .total).minus (Sql.the .paid) |> .minus (Sql.the .discount).orZero

--| The most left to pay first.
def byLeft: Sql.Ordered Books Invoice Invoice :=
  Invoices.table.all.ordered left.descending |> .thenBy (Sql.ascending .id)

--| Those where something is left.
def open: Sql.Query Books Invoice := Invoices.table.all.whereThat (left.passes (Sql.moreThan 0))

--| What is left in all.
def owed: Sql.One Books Int := open.total left.sumOrZero

def books: Books := {
  invoices = [
    { id = 1, total = 100, paid = 30, discount = None },
    { id = 2, total = 500, paid = 100, discount = Some 390 },
    { id = 3, total = 80, paid = 95, discount = None }
  ],
  payments = [
    { id = 1, invoice = 1, amount = 10 },
    { id = 2, invoice = 1, amount = 20 },
    { id = 3, invoice = 3, amount = 95 }
  ]
}

test "the most left first, one paid too much below nothing" :=
  byLeft.run books |> .map .id == [1, 2, 3]
    ∧ open.run books |> .map .id == [1, 2]
    ∧ owed.run books == 80
    ∧ (byLeft.select (Sql.Choice.of ((left: Int) => left) |> .with left)).run books == [70, 10, -15]

--| Each invoice's number and total, with what its payments come to, 0 where
--| there are none.
def received: Sql.Groups Books (Nat, Nat) Int :=
  Invoices.table.all.leftJoin Payments.table.all Books.paymentOf.fromTarget
    |> .groupByAll (Sql.ofLeft .id, Sql.ofLeft .total) (Sql.ifAny .amount).sumOrZero

--| The same with no column for what is paid: the payments are added up.
def byTotalLessPayments: Sql.Ordered Books (Sql.Group (Nat, Nat) Int) (Sql.Group (Nat, Nat) Int) :=
  received.ordered (Sql.byKey.second.minus Sql.byTotal).descending |> .thenBy Sql.byKey.first.ascending

test "a total less the payments of another table" :=
  byTotalLessPayments.run books |> .map (group => (group.key.fst, group.key.snd.toInt - group.total))
    == [(2, 500), (1, 70), (3, -15)]
    ∧ byTotalLessPayments.statement.text.endsWith
        "order by (cast(\"key.snd\" as bigint) - cast(\"total\" as bigint)) desc, \"key.fst\""

--| An invoice whose total is more than what is paid is one that the condition
--| on their difference keeps, and no other is.
theorem lessPaidIsKept ∀ (invoice: Invoice):
    (((Sql.the .total).minus (Sql.the .paid)).passes (Sql.moreThan 0)).holds invoice = (invoice.paid < invoice.total) :=
  Sql.minusMoreThanHolds .total .paid invoice
