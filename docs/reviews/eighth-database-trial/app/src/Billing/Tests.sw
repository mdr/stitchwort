--| The whole service on the model, with no database.
namespace Billing.Tests

import Billing.Access (Hired, NewMember)
import Billing.Customers (NewCustomer)
import Billing.Invoicing (InvoiceView, NewLine, NewPayment)
import Billing.Listing (Page)
import Billing.Model (Agency, Invoice, Member)
import Billing.Model.Role (Admin, Editor, Reader)
import Billing.Model.State (Draft, Paid, Sent, Void)
import Billing.Money.Rate (Reduced, Standard)
import Billing.Service (respond)
import Std (Crypto, Date, Fail, Http, Json, List, Nat, Option, Result, Sql, Text)
import Std.Http (Request, Response)
import Std.Http.Method (Patch, Post, Put)
import Std.Sql.Way (Kept, Reversed)

def today: Date := Date.of 2026 12 26

def member (id: Nat) (name: Text) (role: Billing.Model.Role): Member :=
  { id, name, role, tokenHash = Crypto.sha256Hex name }

def agency: Agency := {
  staff = [member 1 "ann" Admin, member 2 "ed" Editor, member 3 "rae" Reader],
  customers = [
    { id = 1, name = "Åkerlund", email = "a@example.org", country = "SE", termDays = 30 },
    { id = 2, name = "Bolt, Ltd", email = "b@example.org", country = "GB", termDays = 14 }
  ],
  invoices = [],
  lines = [],
  payments = []
}

def as (name: Text) (request: Request): {Fail} Request :=
  let header := (Http.Header.parse "authorization" "Bearer ${name}").orFail "no header can hold that token"
  { request | headers = request.headers.with header }

def put (target body: Text) [auto good: Http.Target.served target = True]: Request :=
  Http.Test.request Put target body.utf8

def patch (body: Text): Request := Http.Test.request Patch "/invoices/1" body.utf8

--| The answers to `requests` in turn, and the agency afterwards.
def servedOn (day: Date) (from: Agency) (way: Sql.Way) (requests: List Request): (Agency, List Response) :=
  Sql.onModel from way (() => requests.map (Http.answer (respond day "new-token")))

def served (requests: List Request): {Fail} (Agency, List Response) :=
  servedOn today agency Kept (requests.map (as "ed"))

def statuses (requests: List Request): {Fail} List Nat := (served requests).snd.map .status.code

def draft: Request := Http.Test.postText "/invoices" "{\"customer\":1,\"reference\":\"PO 7\"}"
def lines: Request :=
  Http.Test.put "/invoices/1/lines"
    ([
      { description = "design", quantity = { thousandths = 1250 }, price = 8000, vat = Standard },
      { description = "a \"book\", signed", quantity = { thousandths = 3000 }, price = 999, vat = Reduced }
    ]: List NewLine)
def send: Request := Http.Test.postText "/invoices/1/send" ""
def pay (reference: Text) (amount: Nat): Request :=
  Http.Test.postText "/invoices/1/payments"
    "{\"reference\":\"${reference}\",\"amount\":${amount},\"day\":\"2026-12-27\"}"

test "no token and an unknown one are a 401, a reader who writes a 403, and only an admin hires" :=
  let hire := Http.Test.post "/staff" ({ name = "zoe", role = Reader }: NewMember)
  (servedOn today agency Kept [
        draft,
        as "eve" draft,
        as "rae" draft,
        as "rae" (Http.Test.get "/customers"),
        as "ed" hire,
        as "ann" hire,
        Http.Test.get "/health"
      ]).snd.map .status.code
    == [401, 401, 403, 200, 403, 201, 200]

test "drafted, lined, sent and paid in two parts, a payment sent twice being one" :=
  let (after, answers) :=
    served [draft, lines, send, pay "a" 10000, pay "a" 10000, pay "b" 5148, pay "b" 5147, pay "c" 1]
  answers.map .status.code == [201, 204, 200, 201, 201, 422, 201, 409]
    ∧ (answers.get 3) == (answers.get 4)
    ∧ after.invoices.map (invoice => (invoice.state, invoice.total, invoice.numberText))
      == [(Paid, 15147, Some "INV-2026-0001")]
    ∧ after.payments.map .amount |> .sort == [5147, 10000]

test "a sent invoice changes no more, and can't be sent again" :=
  statuses [draft, lines, send, lines, send, patch "{\"note\":\"x\"}"] == [201, 204, 200, 409, 409, 409]

test "voided from draft or sent, and not when part is paid" :=
  let void := Http.Test.postText "/invoices/1/void" ""
  statuses [draft, void, void] == [201, 204, 409]
    ∧ statuses [draft, lines, send, void, send] == [201, 204, 200, 204, 409]
    ∧ statuses [draft, lines, send, pay "a" 1, void] == [201, 204, 200, 201, 409]

test "a field left out stays, and null clears" :=
  let (after, _) := served [draft, patch "{\"note\":\"hello\",\"due\":\"2027-01-31\"}", patch "{\"reference\":null}"]
  after.invoices.map (invoice => (invoice.note, invoice.due, invoice.reference))
    == [(Some "hello", Some (Date.of 2027 1 31), None)]

test "odd bodies are refused" :=
  statuses [
    draft,
    put "/invoices/1/lines" "[{\"description\":\"x\",\"quantity\":0.0001,\"price\":1,\"vat\":\"zero\"}]",
    put "/invoices/1/lines" "[{\"description\":\"x\",\"quantity\":1,\"price\":-1,\"vat\":\"zero\"}]",
    put "/invoices/1/lines" "[{\"description\":\"x\",\"quantity\":1,\"price\":1,\"vat\":\"lots\"}]",
    put "/invoices/1/lines" "[{\"description\":\"x\",\"quantity\":0,\"price\":1,\"vat\":\"zero\"}]",
    patch "{\"due\":\"2026-02-30\"}",
    Http.Test.get "/invoices?state=sent,lost",
    Http.Test.get "/invoices?from=2026-02-30"
  ]
    == [201, 400, 400, 400, 422, 400, 400, 400]

def draftOf (id: Nat): Invoice := {
  id,
  customer = 1,
  state = Draft,
  day = today,
  due = None,
  note = None,
  reference = None,
  total = 100,
  overdue = False,
  year = None,
  number = None
}

--| Two drafts of 1.00, and one sent of 1.00 with nothing paid.
def three: Agency :=
  let sent := { draftOf 3 | state = Sent, year = Some 2026, number = Some 1, due = Some today }
  { agency | invoices = [draftOf 1, draftOf 2, sent] }

def status (request: Request): () → {Sql Agency} Nat := () =>
  (Http.answer (respond today "new-token") request).status.code

test "two copies send two drafts at once: two numbers, whatever the order" :=
  let sends := [Http.Test.postText "/invoices/1/send" "", Http.Test.postText "/invoices/2/send" ""].map (as "ed")
  (Sql.everyOrder status three sends).all (after =>
    after.answered.map .answer == [200, 200] ∧ (after.now.invoices.filterMap .number).sort == [1, 2, 3])

test "two payments at once never come to more than the total, and one sent twice at once is one" :=
  let pay := (reference: Text) =>
    as "ed"
      (Http.Test.postText "/invoices/3/payments"
        "{\"reference\":\"${reference}\",\"amount\":60,\"day\":\"2026-12-27\"}")
  (Sql.everyOrder status three [pay "a", pay "b"]).all (after =>
    (after.answered.map .answer).sort == [201, 422] ∧ after.now.payments.sumBy .amount == 60)
    ∧ (Sql.everyOrder status three [pay "a", pay "a"]).all (after =>
      after.answered.map .answer == [201, 201] ∧ after.now.payments.length == 1)

def listed (target: Text) [auto good: Http.Target.served target = True]: {Fail} (List Nat, Option Text) :=
  let (_, answers) := servedOn today three Reversed [as "rae" (Http.Test.get target)]
  match (answers.head.orFail "no answer").json Page with
    | Ok page => (page.invoices.map .id, page.next)
    | Err error => Fail.fail "${error}"

test "a page, the link to the next, and the last" :=
  listed "/invoices?limit=2&state=draft,sent&search=%C3%85KER"
    == ([3, 2], Some "/invoices?state=draft%2Csent&search=%C3%85KER&after=${today.days}.2&limit=2")
