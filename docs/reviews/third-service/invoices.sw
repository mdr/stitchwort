-- An invoice service. POST /invoices opens an invoice for a customer,
-- POST /invoices/{id}/lines adds a line to it, GET /invoices/{id} shows it,
-- GET /invoices/{id}/totals adds it up, POST /invoices/{id}/payment closes it.
import Std (Env, Fail, Http, IO, List, Nat, Result, SafeNat, Secret, State, Throw)
import Std.Http (ApiError, Hole, Path, Request, Response, Route, Status)
import Std.Http.Method (Get, Head, Post)

--| A tax rate in whole percent: never more than the whole price.
@[json]
type Rate = { @[json.digits] percent: Nat, ok: percent ≤ 100 }

--| One line of an invoice: so many of a thing at a price each, in pence.
@[json]
type Line = {
  what: Text,
  @[json.digits] quantity: Nat,
  @[json.digits] unitPence: Nat,
  rate: Rate,
  some: 0 < quantity
}

@[json]
type Customer = { name: Text, email: Text }

@[json]
type Invoice = { customer: Customer, lines: List Line, paid: Bool }

--| Everything the service knows. An invoice's number is its place, from 1.
@[json]
type Book = { invoices: List Invoice }

@[json]
type NewLine = {
  what: Text,
  quantity: SafeNat,
  unitPence: SafeNat,
  taxPercent: SafeNat
}

@[json]
type Totals = {
  @[json.digits] net: Nat,
  @[json.digits] tax: Nat,
  @[json.digits] gross: Nat
}

--| Pence before tax.
def Line.net (line: Line): Nat := line.quantity * line.unitPence

--| The tax in pence, rounded to the nearest penny, a half going up.
def Line.tax (line: Line): Nat := (line.net * line.rate.percent + 50) / 100

def Line.gross (line: Line): Nat := line.net + line.tax

def Invoice.net (invoice: Invoice): Nat := (invoice.lines.map (.net)).sum

def Invoice.tax (invoice: Invoice): Nat := (invoice.lines.map (.tax)).sum

--| What the customer pays: the tax is rounded on each line, then added up.
def Invoice.gross (invoice: Invoice): Nat := invoice.net + invoice.tax

def Invoice.totals (invoice: Invoice): Totals := { net = invoice.net, tax = invoice.tax, gross = invoice.gross }

type Refusal = | NoSuchInvoice | AlreadyPaid | Full | NothingToPay

def Book.invoice (book: Book) (id: Nat): Option Invoice := if id == 0 then None else book.invoices.get (id - 1)

--| The invoice with one more line, unless it is paid or has `most` lines.
def Invoice.add (invoice: Invoice) (line: Line) (most: Nat): Result Invoice Refusal :=
  if invoice.paid then Err AlreadyPaid
  else if invoice.lines.length ≥ most then Err Full
  else Ok { invoice | lines = invoice.lines ++ [line] }

def Invoice.pay (invoice: Invoice): Result Invoice Refusal :=
  if invoice.paid then Err AlreadyPaid
  else if invoice.lines.isEmpty then Err NothingToPay
  else Ok { invoice | paid = True }

--| The book with invoice `id` changed by `change`.
def Book.update (book: Book) (id: Nat) (change: Invoice → Result Invoice Refusal): Result Book Refusal :=
  let Some invoice := book.invoice id else Err NoSuchInvoice
  (change invoice).map (changed => { invoices = book.invoices.set (id - 1) changed })

type Settings = { port: Nat, key: Secret, mostLines: Nat }

def Settings.read (): {Env, Fail} Settings :=
  let port := Env.getOr "INVOICE_PORT" "8080"
  let most := Env.getOr "INVOICE_MOST_LINES" "50"
  {
    port = (port.toNat.filter (n => n ≤ 65535)).orFail "INVOICE_PORT: expected a number up to 65535, got '${port}'",
    key = (Secret.fromEnv "INVOICE_KEY").orFail "INVOICE_KEY: not set",
    mostLines = most.toNat.orFail "INVOICE_MOST_LINES: expected a number, got '${most}'"
  }

--| The line a request asks for, or the reason it can't be one.
def priced (new: NewLine): {Throw ApiError} Line :=
  if new.taxPercent.toNat > 100 then
    Http.refuse Status.unprocessable "tax_over_100" "tax is a percentage of the price, at most 100"
  else if new.quantity.toNat = 0 then
    Http.refuse Status.unprocessable "nothing_ordered" "a line is for at least one of something"
  else
    {
      what = new.what,
      quantity = new.quantity.toNat,
      unitPence = new.unitPence.toNat,
      rate = { percent = new.taxPercent.toNat, ok = arithmetic },
      some = arithmetic
    }

def refused: Refusal → {Throw ApiError} a
  | NoSuchInvoice => Http.refuse Status.notFound "no_such_invoice" "no invoice has that number"
  | AlreadyPaid => Http.refuse Status.conflict "already_paid" "a paid invoice can't be changed"
  | Full => Http.refuse Status.conflict "invoice_full" "this invoice has all the lines it may"
  | NothingToPay => Http.refuse Status.conflict "nothing_to_pay" "an invoice with no lines can't be paid"

def Settings.guard (settings: Settings) (request: Request): {Throw ApiError} () := match request.method with
  | Get => ()
  | Head => ()
  | _ =>
    if request.headers.get "x-invoice-key" == Some settings.key.reveal then ()
    else Http.refuse Status.unauthorized "no_key" "changing an invoice needs the key in x-invoice-key"

def Paths.invoice: Path Nat := Path.from "invoices" |> .hole (Hole.nat "id")

def changed (id: Nat) (change: Invoice → Result Invoice Refusal): {Throw ApiError, State Book} Invoice :=
  match (State.get ()).update id change with
    | Err refusal => refused refusal
    | Ok book =>
      State.put book
      let Some invoice := book.invoice id else refused NoSuchInvoice
      invoice

def respond (settings: Settings) (request: Request): {Throw ApiError, Fail, State Book} Response :=
  settings.guard request
  Http.Routes.respond
    [
      Route.on Post (Path.from "invoices" |> .body Customer) (customer =>
        let invoices := (State.get ()).invoices ++ [{ customer, lines = [], paid = False }]
        State.put { invoices }
        Http.created (Paths.invoice.link invoices.length)),
      Route.on Get Paths.invoice (id =>
        let Some invoice := (State.get ()).invoice id else refused NoSuchInvoice
        Http.ok invoice),
      Route.on Get (Paths.invoice |> .at "totals") (id =>
        let Some invoice := (State.get ()).invoice id else refused NoSuchInvoice
        Http.ok invoice.totals),
      Route.on Post (Paths.invoice |> .at "lines" |> .body NewLine) ((id, new) =>
        let line := priced new
        Http.created (changed id (.add line settings.mostLines)).totals),
      Route.on Post (Paths.invoice |> .at "payment") (id => Http.ok (changed id (.pay)).totals)
    ]
    request

def main(): {IO, Fail, Partial} () := Env.real (() =>
  let settings := Settings.read ()
  State.eval ({ invoices = [] }: Book) (() => Http.serveWith (port := settings.port) (respond settings)))

--| The answers to `requests` in turn, from a service that starts empty.
def served (requests: List Request): Result (List Response) Text := Fail.toResult (() =>
  Env.fixed [("INVOICE_KEY", "sesame"), ("INVOICE_MOST_LINES", "2")] (() =>
    let settings := Settings.read ()
    State.eval ({ invoices = [] }: Book) (() => requests.map (Http.answer (respond settings)))))

def keyed (request: Request): Request := request.withHeader "x-invoice-key" "sesame"

def open: Request := keyed (Http.Test.post "/invoices" ({ name = "Ada", email = "ada@example.org" }: Customer))

def line (quantity unitPence taxPercent: SafeNat): Request :=
  keyed (Http.Test.post "/invoices/1/lines" ({ what = "widget", quantity, unitPence, taxPercent }: NewLine))

test "an invoice adds up, tax rounded on each line" :=
  (served [open, line 3 333 20, line 1 5 50, Http.Test.get "/invoices/1/totals"]).map (.map (.body.toText))
    == Ok [
      Some "\"/invoices/1\"",
      Some "{\"net\":999,\"tax\":200,\"gross\":1199}",
      Some "{\"net\":1004,\"tax\":203,\"gross\":1207}",
      Some "{\"net\":1004,\"tax\":203,\"gross\":1207}"
    ]

test "each way of going wrong has its status" :=
  (served [
    Http.Test.post "/invoices" ({ name = "Ada", email = "ada@example.org" }: Customer),
    open,
    line 1 100 101,
    line 0 100 20,
    keyed (Http.Test.request Post "/invoices/1/payment" "".utf8),
    line 1 100 20,
    line 1 100 20,
    line 1 100 20,
    keyed (Http.Test.request Post "/invoices/1/payment" "".utf8),
    line 1 100 20,
    keyed (Http.Test.request Post "/invoices/7/payment" "".utf8),
    Http.Test.get "/invoices/0"
  ]).map
    (.map (.status.code))
    == Ok [401, 201, 422, 422, 409, 201, 201, 409, 200, 409, 404, 404]

--| The tax on a line is never more than its price.
theorem Line.taxAtMostNet ∀ (line: Line): line.tax ≤ line.net :=
  arithmetic [Nat.leMulLeft line.rate.percent 100 line.net line.rate.ok]

--| Sums of two columns add up to the sum of the two together.
theorem sumBoth ∀ (lines: List Line): (lines.map (.net)).sum + (lines.map (.tax)).sum = (lines.map (.gross)).sum :=
  match lines with
    | [] => byComputing
    | [line, ..rest] =>
      rewrite List.sumCons line.net (rest.map (.net)),
          List.sumCons line.tax (rest.map (.tax)),
          List.sumCons line.gross (rest.map (.gross)),
          <- sumBoth rest then
        arithmetic

--| What an invoice asks for is the sum of what its lines ask for.
theorem Invoice.grossIsSumOfLines ∀ (invoice: Invoice): invoice.gross = (invoice.lines.map (.gross)).sum :=
  sumBoth invoice.lines

--| A line that is accepted raises the invoice by exactly that line.
theorem Invoice.addRaisesByLine ∀ (invoice: Invoice) (line: Line) (most: Nat) (after: Invoice)
    (added: invoice.add line most = Ok after):
    after.gross = invoice.gross + line.gross :=
  match invoice.paid with
    | False =>
      match invoice.lines.length ≥ most with
        | False =>
          rewrite <- Result.okInjective added, List.mapAppend, List.mapAppend, List.sumAppend, List.sumAppend then
            arithmetic

--| A paid invoice never changes: no line is added to it.
theorem Invoice.paidIsClosed ∀ (invoice: Invoice) (line: Line) (most: Nat)
    (paid: invoice.paid = True):
    invoice.add line most = Err AlreadyPaid :=
  cases

--| Whatever a request asks for, a line that is accepted is for something, and taxed at most its price.
theorem pricedIsSound ∀ (new: NewLine) (line: Line)
    (answered: Throw.toResult (() => priced new) = Ok line):
    0 < line.quantity ∧ line.tax ≤ line.net :=
  (line.some, Line.taxAtMostNet line)
