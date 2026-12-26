--| The routes, and the program: `serve` (or no argument), `nightly`, or
--| `admin NAME` for the first admin's token.
namespace Billing.Service

import Billing.Access (NewMember, hired, hiring, newMember, newToken, reading, writing)
import Billing.Customers (NewCustomer)
import Billing.Invoicing (InvoicePatch, NewCredit, NewInvoice, NewLine, NewPayment)
import Billing.Model (Agency, Staff, Tables)
import Billing.Model.Role (Admin)
import Billing.Schema (Schema)
import Std (
  Bool,
  Clock,
  Crypto,
  Date,
  Entropy,
  Env,
  Fail,
  Http,
  IO,
  Int,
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
import Std.Http (ApiError, Hole, Path, Request, Response, Route, Status)
import Std.Http.Method (Get, Patch, Post, Put)

def Paths.invoice: Path Nat := Path.from "invoices" |> .hole (Hole.nat "id")
def Paths.resolve: Path Nat := Paths.invoice |> .at "resolve"
def Paths.year: Path Nat := Path.from "years" |> .hole (Hole.nat "year")

--| Asks the database something: 503 if it doesn't answer, the reason being in the log.
def health (): {Sql Agency, Throw ApiError} Response := match Fail.toResult (() => Staff.table.all.any.fetch) with
  | Ok _ => Http.ok "up"
  | Err why => Throw.throw { Http.busy why | code = "database_down", message = "the database doesn't answer" }

--| The answer to a request that comes on the day `today`. `token` is a new
--| one, for whoever may be taken on.
def respond (today: Date) (token: Text) (request: Request): {Sql Agency, Fail, Throw ApiError} Response :=
  Http.Routes.respond
    [
      Route.fixed Get (Path.from "health") health,
      Route.on Post (Path.from "staff" |> .body NewMember) (new =>
        hiring request (hired token (Crypto.sha256Hex token) new)),
      Route.on Post (Path.from "customers" |> .body NewCustomer) (new => writing request (Billing.Customers.added new)),
      Route.fixed Get (Path.from "customers") (() => reading request Billing.Customers.listed),
      Route.on Get Billing.Listing.Paths.invoices (ask => reading request (Billing.Listing.listed ask)),
      Route.on Get Billing.Listing.Paths.export (ask => reading request (Billing.Listing.exported ask)),
      Route.on Post (Path.from "invoices" |> .body NewInvoice) (new =>
        writing request (Billing.Invoicing.drafted today new)),
      Route.on Get Paths.invoice (id => reading request (Billing.Invoicing.shown id)),
      Route.on Patch (Paths.invoice |> .body InvoicePatch) ((id, patch) =>
        writing request (Billing.Invoicing.patched id patch)),
      Route.on Put (Paths.invoice |> .at "lines" |> .body (List NewLine)) ((id, lines) =>
        writing request (Billing.Invoicing.relined id lines)),
      Route.on Post (Paths.invoice |> .at "send") (id => writing request (Billing.Invoicing.sent today id)),
      Route.on Post (Paths.invoice |> .at "dispute") (id => writing request (Billing.Invoicing.disputed id)),
      Route.on Post Paths.resolve (id => writing request (Billing.Invoicing.resolved id)),
      Route.on Post (Paths.invoice |> .at "void") (id => writing request (Billing.Invoicing.voided id)),
      Route.on Post (Paths.invoice |> .at "payments" |> .body NewPayment) ((id, new) =>
        writing request (Billing.Invoicing.paid id new)),
      Route.on Post (Paths.invoice |> .at "credits" |> .body NewCredit) ((id, new) =>
        writing request (Billing.Invoicing.credited today id new)),
      Route.on Get (Paths.year |> .at "report") (year => reading request (Billing.Reports.reported today year)),
      Route.on Get (Paths.year |> .at "invoices.csv") (year => reading request (Billing.Reports.exported year))
    ]
    request

--| A line for each request: when, what, the status, how long it took, and
--| the reason of a failure. The query isn't in it, since a search may name
--| somebody.
def logged (request: Request): {Clock, Entropy, IO, Sql Agency, Fail, Throw ApiError} Response :=
  let start := Clock.now ()
  let token := newToken ()
  let outcome := Http.outcome (respond start.date token) request
  let took := (Clock.now ()).sinceEpoch - start.sinceEpoch
  let why := (outcome.failure.orElse outcome.refusal).map (why => ": ${why}") |> .getOr ""
  let path := Text.joinWith request.path "/"
  IO.print "${start} ${request.method.name} /${path} ${outcome.response.status.code} ${took / 1000}ms${why}"
  outcome.response

type Settings = { database: Postgres.Settings, port: Nat }

--| The database from `BILLING_DB_HOST`, `_PORT`, `_USER`, `_NAME` and
--| `_PASSWORD`, and the port to listen on from `BILLING_PORT`.
def Settings.read (): {Env, Fail} Settings :=
  let written := Env.getOr "BILLING_PORT" "8080"
  {
    database = Postgres.Settings.fromEnv "BILLING_DB",
    port = (written.toNat.filter (n => n ≤ 65535)).orFail
      "BILLING_PORT: expected a number up to 65535, got '${written}'"
  }

def noted (notes: List Text): {IO} () := notes.forEach (note => IO.printError "the database: ${note}")

--| Marks what is overdue today, and prints it.
def nightly (): {Clock, IO, Sql Agency, Fail} () :=
  let today := (Clock.now ()).date
  match Throw.toResult (() => Billing.Reports.marked today) with
    | Err why => Fail.fail why
    | Ok found =>
      found.forEach (invoice =>
        IO.print "${invoice.numberText.getOr ""} is overdue, due ${(invoice.due.map .text).getOr ""}")
      IO.print "${today}: marked ${found.length} as overdue"

--| Takes on an admin and prints their token: how the first of the staff comes in.
def admin (name: Text): {Entropy, IO, Sql Agency, Fail} () :=
  let token := newToken ()
  match (newMember name Admin (Crypto.sha256Hex token)).save with
    | Ok _ => IO.print token
    | Err clash => Fail.fail "${clash}"

def main (): {IO, Fail, Partial} () := Net.real (() =>
  Entropy.system (() =>
    Clock.real (() =>
      Env.real (() =>
        let settings := Settings.read ()
        let withDatabase := (body: () → {Sql Agency, Clock, Entropy, IO, Fail, Partial} ()) =>
          Sql.overPostgres settings.database Schema.current
            (tables := Tables.all)
            (accepted := Tables.leftOver)
            (notes := noted)
            body
        match IO.args () with
          | [] => withDatabase (() =>
            Http.serveWith (port := settings.port) logged (unread := refused => IO.print refused.line))
          | ["nightly"] => withDatabase nightly
          | ["admin", name] => withDatabase (() => admin name)
          | _ => Fail.fail "expected no argument, `nightly` or `admin NAME`"))))
