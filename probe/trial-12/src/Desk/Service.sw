namespace Desk.Service

import Desk.Api (Api, AskView, Clash, NewAsk, RefundView, Report)
import Desk.Cobalt (Account, Refund)
import Desk.Schema (Schema)
import Desk.Store (
  Ask,
  Asks,
  Desk,
  Refunds,
  Row,
  Standing,
  Tables,
  askFor,
  put,
  refundBy,
  refundsWith,
  settle,
  waiting
)
import Std (
  Clock,
  Duration,
  Emit,
  Entropy,
  Env,
  Fail,
  Http,
  IO,
  Json,
  List,
  Nat,
  Net,
  Option,
  Postgres,
  Result,
  Sql,
  Text,
  Throw
)
import Std.Http (ApiError, Client, Problem, Request, Response, Route, Status, Unfinished)
import Std.Sql.Clash (Taken)

def Row.view (row: Row): RefundView := {
  id = row.id,
  payment = row.payment,
  pence = row.pence,
  customer = row.customer,
  status = row.status,
  created = row.created
}

def Ask.view (ask: Ask): AskView :=
  { request = ask.request, standing = Standing.spelling.word ask.standing, refund = ask.refund }

def listed (status: Option Text): {Sql Desk, Fail} List RefundView := (refundsWith status).fetch.map .view

def shown (id: Text): {Sql Desk, Fail, Throw ApiError} RefundView :=
  let Some row := (refundBy id).first.fetch else Http.refuse Status.notFound "no_such_refund" "no refund has that id"
  row.view

--| Writes down what is wanted. The company hears of it at the next sync.
def asked (new: NewAsk): {Clock, Sql Desk, Fail, Throw ApiError} Result AskView Clash :=
  let now := Clock.now ()
  let ask := (id: Nat) => ({
    id,
    request = new.request,
    payment = new.payment,
    pence = new.pence.toNat,
    placed = now,
    standing = Waiting,
    refund = None
  }: Ask)
  match (Asks.table.add ask).save with
    | Ok id => Ok (ask id).view
    | Err (Taken _) =>
      let Some old := (askFor new.request).first.fetch else Http.refuse Status.conflict "try_again" "ask again"
      if old.payment == new.payment ∧ old.pence == new.pence.toNat then Ok old.view
      else Err { request = old.request, payment = old.payment, pence = old.pence }
    | Err _ => Http.refuse Status.unprocessable "not_saved" "the request could not be saved"

def written (write: Sql.Write Desk): {Sql Desk, Fail} () := match write.save with
  | Ok _ => ()
  | Err clash => Fail.fail "the database refused a write: ${clash}"

--| Sends one request to the company and writes the answer down: whether there was one.
def sent (account: Account) (ask: Ask): {Client, Sql Desk, Emit Text, Fail} Bool :=
  match account.refund "desk-ask-${ask.id}" ask.payment "desk-${ask.id}" ask.pence with
    | Ok refund =>
      written (settle ask.id Accepted (Some refund.id))
      True
    | Err (Problem.Refused response _) if response.status == Status.of 402 =>
      written (settle ask.id Standing.Refused None)
      True
    | Err problem =>
      Emit.emit "ask ${ask.id}: ${problem.describe}"
      False

def Refund.row (refund: Refund): Row := {
  id = refund.id,
  payment = refund.payment,
  pence = refund.amount.value,
  customer = refund.customer.map .value,
  status = refund.status.word,
  reference = refund.reference,
  created = refund.created
}

--| Puts each refund in the table, in place of what was there of it.
def store (rows: List Row): {Sql Desk, Fail} () := rows.forEach (row => written (put row))

--| Sends what waits, then takes all the company has.
@[allow "split-transaction"] -- a call can't be in a transaction, and `settle` looks again whether the request waits
def synced (account: Account) (): {Client, Clock, Sql Desk, Emit Text, Fail} Report :=
  Client.allWithin (Duration.ofSeconds 20) (() => account.calling (() =>
    let sent := waiting.fetch.filter (ask => sent account ask)
    let (sifted, whole) := match account.refunds () with
      | Ok sifted => (sifted, True)
      | Err unfinished =>
        Emit.emit "the list of refunds: ${unfinished.describe}"
        (Json.sift unfinished.items, False)
    sifted.bad.forEach (bad => Emit.emit "a refund that doesn't read: ${bad.describe}")
    let rows := sifted.good.map .row
    let fits := rows.filter (row => (put row).refused.isNone)
    (rows.filter (row => (put row).refused.isSome)).forEach (row => Emit.emit "refund ${row.id}: the database can't hold it")
    store fits
    {
      sent = sent.length,
      kept = fits.length,
      bad = sifted.bad.length + rows.length - fits.length,
      whole
    }))

def respond (account: Account) (request: Request): {Client, Clock, Sql Desk, Emit Text, Fail, Throw ApiError} Response :=
  Http.Routes.respond
    [
      Route.serving Api.refunds listed,
      Route.serving Api.refund shown,
      Route.serving Api.ask asked,
      Route.serving Api.sync (synced account)
    ]
    request

def main (): {IO, Fail, Partial} () := Net.real (() =>
  Entropy.system (() =>
    Clock.real (() =>
      Env.real (() =>
        let account := Account.fromEnv ()
        let database := Postgres.Settings.fromEnv "DESK_DB"
        let port := (Env.getOr "PORT" "8090").toNat.orFail "PORT: expected a number"
        Sql.overPostgres database Schema.current (tables := Tables.all) (() =>
          Client.overNet (() => Http.serveWith (port := port) (request => Emit.forEach (line => IO.printError line) (() => respond account request))))))))
