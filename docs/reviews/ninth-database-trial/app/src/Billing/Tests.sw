--| The whole service on the model, with no database.
namespace Billing.Tests

import Billing.Access (Hired, NewMember)
import Billing.Customers (NewCustomer)
import Billing.Invoicing (InvoiceView, NewLine, NewPayment)
import Billing.Listing (Page)
import Billing.Model (Agency, Invoice, Member)
import Billing.Model.Role (Admin, Editor, Reader)
import Billing.Model.State (Disputed, Draft, Paid, Sent, Void)
import Billing.Money.Rate (Reduced, Standard)
import Billing.Service (respond)
import Std (Bool, Crypto, Csv, Date, Fail, Http, Json, List, Nat, Option, Result, Sql, Text)
import Std.Http (Request, Response)
import Std.Http.Method (Patch, Post, Put)
import Std.Sql.Way (Kept, Reversed)

def today: Date := Date.of 2026 12 26

def member (id: Nat) (name: Text) (role: Billing.Model.Role): Member :=
  { id, name, role, tokenHash = Crypto.sha256Hex name }

def agency: Agency := {
  staff = [member 1 "ann" Admin, member 2 "ed" Editor, member 3 "rae" Reader],
  customers = [
    { id = 1, email = "a@example.org", country = "SE", termDays = 30, legalName = "Åkerlund", tradingName = None },
    {
      id = 2,
      email = "b@example.org",
      country = "GB",
      termDays = 14,
      legalName = "Bolt, Ltd",
      tradingName = Some "Bolt"
    }
  ],
  invoices = [],
  lines = [],
  payments = [],
  credits = []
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
  number = None,
  toPay = 100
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
  let (first, next) := listed "/invoices?limit=2&state=draft,sent&search=%C3%85KER"
  first == [3, 2]
    ∧ next.any (.startsWith "/invoices?state=draft%2Csent&search=%C3%85KER&after=")
    ∧ next.any (.endsWith "&limit=2")

--| Seven sent invoices, of which some are overdue and some partly paid.
def seven: Agency := { agency |
  invoices = (1 ..= 7).map (id =>
    { draftOf id | state = Sent, toPay = id * 13 % 5 * 20, overdue = id % 2 == 1, number = Some id, year = Some 2026 })
}

--| The numbers on every page, going by each page's own link to the next.
def everyPage (target: Text) (fuel: Nat): {Fail} List (List Nat) := match fuel with
  | 0 => Fail.fail "the pages don't end"
  | Succ fuel =>
    let (path, query) := Http.Test.target target
    let request := { Http.Test.get "/" | path, query }
    let (_, answers) := servedOn today seven Reversed [as "rae" request]
    match (answers.head.orFail "no answer").json Page with
      | Err error => Fail.fail "${error}"
      | Ok page =>
        let numbers := page.invoices.map .id
        match page.next with
          | None => [numbers]
          | Some next => [numbers, ..everyPage next fuel]

test "the links go through the whole list, with its filters and its order" :=
  everyPage "/invoices?sort=-left&limit=3" 9 == [[3, 6, 1], [4, 7, 2], [5]]
    ∧ everyPage "/invoices?overdue=true&sort=left&limit=2" 9 == [[5, 7], [1, 3]]

test "the export is the same list, whole" :=
  let (_, answers) := servedOn today seven Kept [as "rae" (Http.Test.get "/invoices.csv?overdue=true&sort=left")]
  let text := (answers.head.flatMap .body.toText).orFail "no text"
  let rows := (Csv.read text).toOption.orFail "no CSV"
  rows.map (row => (row.head, row.get 7))
    == [
      (Some "invoice", Some "left to pay"),
      (Some "INV-2026-0005", Some "0.00"),
      (Some "INV-2026-0007", Some "0.20"),
      (Some "INV-2026-0001", Some "0.60"),
      (Some "INV-2026-0003", Some "0.80")
    ]

def credit (amount: Nat): Request :=
  Http.Test.postText "/invoices/1/credits" "{\"amount\":${amount},\"reason\":\"a mistake\"}"

test "credits and payments together never come to more than the total, and settle it" :=
  let (after, answers) := served [draft, lines, credit 1, send, credit 5000, pay "a" 10148, pay "b" 10147, credit 1]
  answers.map .status.code == [201, 204, 409, 200, 201, 422, 201, 422]
    ∧ after.invoices.map .state == [Paid]
    ∧ after.credits.map .amount == [5000]

test "credited in full it is settled, a credit has a reason and an amount, and a credited invoice isn't voided" :=
  let bad := Http.Test.postText "/invoices/1/credits" "{\"amount\":1,\"reason\":\" \"}"
  statuses [draft, lines, send, bad, credit 0, credit 1, Http.Test.postText "/invoices/1/void" "", credit 15146]
    == [201, 204, 200, 422, 422, 201, 409, 201]

test "a payment and a credit at once never come to more than the total" :=
  let pay :=
    as "ed" (Http.Test.postText "/invoices/3/payments" "{\"reference\":\"a\",\"amount\":60,\"day\":\"2026-12-27\"}")
  let credit := as "ed" (Http.Test.postText "/invoices/3/credits" "{\"amount\":60,\"reason\":\"late\"}")
  (Sql.everyOrder status three [pay, credit]).all (after =>
    (after.answered.map .answer).sort == [201, 422]
      ∧ after.now.payments.sumBy .amount + after.now.credits.sumBy .amount == 60)

test "the report counts credits, and what is overdue is what they leave" :=
  let (_, answers) := served [draft, lines, send, credit 5000, pay "a" 147, Http.Test.get "/years/2026/report"]
  let report := (answers.last.flatMap (answer => (answer.json Billing.Reports.YearReport).toOption)).orFail "no report"
  report.customers.map (row => (row.invoiced, row.paid, row.credited)) == [(15147, 147, 5000)]

def dispute: Request := Http.Test.postText "/invoices/1/dispute" ""
def resolve: Request := Http.Test.postText "/invoices/1/resolve" ""

test "disputed from sent only, it takes no payment, no credit and no change until it is resolved" :=
  let (after, answers) :=
    served [draft, dispute, lines, send, resolve, dispute, dispute, pay "a" 1, credit 1, lines, resolve, pay "a" 1]
  answers.map .status.code == [201, 409, 204, 200, 409, 204, 409, 409, 409, 409, 204, 201]
    ∧ after.invoices.map .state == [Sent]

test "a reader's requests are refused where they would write, and leave everything as it was" :=
  let (before, _) := served [draft, lines, send, draft]
  let (after, answers) :=
    servedOn today before Kept ([draft, lines, send, pay "a" 1, credit 1, dispute, resolve].map (as "rae"))
  answers.all (.status.code == 403) ∧ after == before

test "a disputed invoice can be voided" :=
  statuses [draft, lines, send, dispute, Http.Test.postText "/invoices/1/void" "", resolve]
    == [201, 204, 200, 204, 204, 409]

test "the night marks what is late, but not while it is disputed; the year's report has both" :=
  let (disputed, _) := served [draft, lines, send, dispute]
  let marks := (from: Agency) =>
    let (after, _) := Sql.onModel from Kept (() => Std.Throw.toResult (() => Billing.Reports.marked (Date.of 2027 6 1)))
    after.invoices.map .overdue
  let reported := (from: Agency) =>
    ((servedOn today from Kept [as "ed" (Http.Test.get "/years/2026/report")]).snd.filterMap (answer =>
      (answer.json Billing.Reports.YearReport).toOption)).flatMap
      (report => report.customers.map .invoiced)
  let (back, _) := servedOn today disputed Kept [as "ed" resolve]
  marks disputed == [False] ∧ marks back == [True] ∧ reported disputed == [15147] ∧ reported back == [15147]

test "a customer goes by the trading name on lists, by the legal name without one, and is found by either" :=
  let (_, answers) :=
    servedOn today agency Kept
      (([
        Http.Test.postText "/invoices" "{\"customer\":2}",
        draft,
        Http.Test.get "/invoices?search=ltd",
        Http.Test.get "/invoices?search=BOLT",
        Http.Test.get "/invoices"
      ]).map
        (as "ed"))
  (answers.drop 2).map (answer => (answer.json Page).toOption.map (page => page.invoices.map .customer))
    == [Some ["Bolt"], Some ["Bolt"], Some ["Åkerlund", "Bolt"]]

test "a customer has a legal name, and no blank trading name" :=
  let new := (names: Text) =>
    Http.Test.postText "/customers" "{${names},\"email\":\"c@example.org\",\"country\":\"GB\",\"termDays\":1}"
  statuses [
    new "\"legalName\":\" \"",
    new "\"legalName\":\"C\",\"tradingName\":\" \"",
    new "\"legalName\":\"C\",\"tradingName\":\"See\"",
    new "\"legalName\":\"C\""
  ]
    == [422, 422, 201, 409]
