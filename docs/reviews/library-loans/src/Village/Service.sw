namespace Village

import Std (Clock, Entropy, Env, Fail, Http, IO, Net, Postgres, SafeNat, Sql, Text, Throw)
import Std.Http (ApiError, Hole, Path, Request, Response, Route)
import Std.Http.Method (Get, Post)

@[json]
type NewReader = { name: Text }

@[json]
type NewLoan = { book: SafeNat, reader: SafeNat }

--| A number the service made: a reader's or a loan's.
@[json]
type Numbered = { @[json.digits] id: Nat }

--| Today, as days since the start of 1970.
def today (): {Clock} Nat := (Clock.now ()).date.days.toNat

def Paths.loan: Path Nat := Path.from "loans" |> .hole (Hole.nat "id") |> .at "return"

def Paths.readerLoans: Path Nat := Path.from "readers" |> .hole (Hole.nat "id") |> .at "loans"

--| The answers to the three requests that change something.
def registerAnswer (new: NewReader): {Throw ApiError, Fail, Sql Library} Response :=
  Http.created ({ id = register new.name }: Numbered)

def lendAnswer (new: NewLoan) (today: Nat): {Throw ApiError, Fail, Sql Library} Response :=
  Http.created ({ id = lend new.book.toNat new.reader.toNat today }: Numbered)

def giveBackAnswer (loan today: Nat): {Throw ApiError, Fail, Sql Library} Response :=
  giveBack loan today
  Http.ok "returned"

--| The service on the day `today`.
def respond (today: Nat) (request: Request): {Throw ApiError, Fail, Sql Library} Response :=
  Http.Routes.respond
    [
      Route.on Post (Path.from "readers" |> .body NewReader) (new => registerAnswer new),
      Route.on Post (Path.from "loans" |> .body NewLoan) (new => lendAnswer new today),
      Route.on Post Paths.loan (loan => giveBackAnswer loan today),
      Route.on Get Paths.readerLoans (reader => Http.ok (outFor reader).fetch),
      Route.fixed Get (Path.from "overdue") (() => Http.ok (overdue today).fetch)
    ]
    request

--| Where the database is: `LOANS_DB_PORT` on this machine, as the user
--| `desk`, the database `loans`.
def settings (): {Env, Fail} Postgres.Settings :=
  let port := Env.getOr "LOANS_DB_PORT" "5432"
  {
    address = { host = "127.0.0.1", port = port.toNat.orFail "LOANS_DB_PORT: expected a number, got '${port}'" },
    user = "desk",
    database = "loans"
  }

--| Fails unless the database is the one the migrations make.
def checked (settings: Postgres.Settings): {Net, Clock, Entropy, Fail, IO} () := match Postgres.connect settings with
  | Err failure => Fail.fail failure.describe
  | Ok connection =>
    let (report, after) := Sql.verify connection Schema.current
    let _ := after.close
    match report with
      | Err why => Fail.fail why
      | Ok report =>
        report.notes.forEach IO.print
        if report.stops.isEmpty then () else Fail.fail (Text.join report.stops '\n')

def main(): {IO, Fail, Partial} () := Net.real (() =>
  Entropy.system (() =>
    Clock.real (() =>
      Env.real (() =>
        let settings := settings ()
        let port := (Env.getOr "PORT" "8080").toNat.orFail "PORT: expected a number"
        checked settings
        Sql.overPostgres settings Schema.current (tables := Tables.all) (() =>
          Http.serveWith (port := port) (request => respond (today ()) request))))))
