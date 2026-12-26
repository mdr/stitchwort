-- Invoices with what is left to pay of each, where payments and credit notes
-- are two tables: the list can be filtered and sorted by it, and no column is
-- kept for it.
import Std (Eq, Fail, Int, List, Nat, Sql, Text)

@[sql]
type Invoice = { id: Nat, customer: Text, total: Nat }

@[sql]
type Payment = { id: Nat, invoice: Nat, amount: Nat }

@[sql]
type Credit = { id: Nat, invoice: Nat, amount: Nat, reason: Text }

type Books = {
  invoices: List Invoice,
  payments: List Payment,
  credits: List Credit
}

def Books.paymentOf: Sql.Link Books Payment Invoice := Sql.link .payments .invoice (to := .invoices) (key := .id)

def Books.creditOf: Sql.Link Books Credit Invoice := Sql.link .credits .invoice (to := .invoices) (key := .id)

def Invoices.table: Sql.Table Books Invoice :=
  Sql.table .invoices (key := .id) |> .referredToBy Books.paymentOf |> .referredToBy Books.creditOf

def Payments.table: Sql.Table Books Payment := Sql.table .payments (key := .id) |> .refersBy Books.paymentOf

def Credits.table: Sql.Table Books Credit := Sql.table .credits (key := .id) |> .refersBy Books.creditOf

--| An invoice with what its payments and its credit notes come to.
type Account = { invoice: Invoice, paid: Int, credited: Int }

def accounts: Sql.WithTotals Books Invoice Account Account :=
  Sql.WithTotals.of (invoice paid credited => { invoice, paid, credited })
    |> .each .invoice Invoices.table.all
    |> .with .paid Payments.table.all Books.paymentOf.fromTarget (Sql.the .amount).sumOrZero
    |> .with .credited Credits.table.all Books.creditOf.fromTarget (Sql.the .amount).sumOrZero

def left: Sql.Expr Account Int := (Sql.the .invoice.total).minus (Sql.the .paid) |> .minus (Sql.the .credited)

--| A customer's invoices that have something left to pay, the most first.
def owedBy (customer: Text): Sql.Ordered Books Account Account :=
  accounts.query.where .invoice.customer (Sql.is customer)
    |> .whereThat (left.passes (Sql.moreThan 0))
    |> .ordered left.descending
    |> .thenBy (Sql.ascending .invoice.id)

def shown (customer: Text) (): {Sql Books, Fail} List (Nat, Int) := (owedBy customer).fetch.map (account =>
  (account.invoice.id, account.invoice.total.toInt - account.paid - account.credited))

def books: Books := {
  invoices = [
    { id = 1, customer = "ann", total = 100 },
    { id = 2, customer = "ann", total = 500 },
    { id = 3, customer = "ann", total = 80 },
    { id = 4, customer = "bob", total = 70 },
    { id = 5, customer = "ann", total = 60 }
  ],
  payments = [
    { id = 1, invoice = 1, amount = 10 },
    { id = 2, invoice = 1, amount = 20 },
    { id = 3, invoice = 3, amount = 80 }
  ],
  credits = [
    { id = 1, invoice = 1, amount = 5, reason = "late" },
    { id = 2, invoice = 1, amount = 6, reason = "broken" },
    { id = 3, invoice = 2, amount = 450, reason = "sent back" }
  ]
}

test "each payment and each credit note counts once, and an invoice with neither is all left" :=
  accounts.query.run books |> .map (account => (account.invoice.id, account.paid, account.credited))
    == [(1, 30, 11), (2, 0, 450), (3, 80, 0), (4, 0, 0), (5, 0, 0)]

test "the most left first, and none that is settled" := (owedBy "ann").run books |> .map .invoice.id == [5, 1, 2]

test "one statement" :=
  (owedBy "ann").statement.text.endsWith
      "where (\"invoice.customer\" = $1) and ((cast((cast(\"invoice.total\" as bigint) - cast(\"paid\" as bigint)) as bigint) - cast(\"credited\" as bigint)) > $2) order by (cast((cast(\"invoice.total\" as bigint) - cast(\"paid\" as bigint)) as bigint) - cast(\"credited\" as bigint)) desc, \"invoice.id\""

--| No invoice is lost, and none comes twice.
theorem allThere ∀ (books: Books): (accounts.query.rows books).map .invoice = books.invoices :=
  accounts.rowsKept books .invoice (_ => byComputing)

--| What an account says is paid is the sum of that invoice's payments.
theorem paidIs ∀ (books: Books) (account: Account)
    (there: account ∈ accounts.query.rows books):
    account.paid
      = (books.payments.sumBy (payment => if payment.invoice == account.invoice.id then payment.amount else 0)).toInt :=
  match (accounts.found books account).forward there with
    | (invoice, _, is) =>
      let payments := Payments.table.all
      rewrite <- is then
        Eq.trans
          (payments.totalBeside .invoice (Sql.the .amount).sumOrZero books .id invoice)
          (payments.sumWhereIs .invoice invoice.id .amount books)

--| Whatever a database answers, each invoice listed is one of the customer's,
--| and its payments and credit notes don't come to its total.
theorem listedAreOwed ∀ (customer: Text) (books: Books) (answer: List Account)
    (allowed: (owedBy customer).Allows books answer) (account: Account)
    (listed: account ∈ answer):
    account.invoice ∈ books.invoices
      ∧ account.invoice.customer = customer
      ∧ account.paid + account.credited < account.invoice.total.toInt :=
  let all := accounts.query
  let theirs := all.where .invoice.customer (Sql.is customer)
  match (owedBy customer).allowedFrom books answer allowed account listed with
    | (_, inRows, is) =>
      let (inTheirs, owing) :=
        theirs.whereSound (left.passes (Sql.moreThan 0)) books account (rewrite <- is then inRows)
      let (inAll, own) := all.whereSound ((Sql.is customer).on .invoice.customer) books account inTheirs
      match (accounts.found books account).forward inAll with
        | (invoice, there, made) =>
          let more: 0 < account.invoice.total.toInt - account.paid - account.credited :=
            rewrite <- Sql.passesMoreThan left 0 account then owing
          (rewrite <- made then there, Sql.isSound .invoice.customer customer account own, arithmetic)
