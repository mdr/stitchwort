-- `Std.Postgres` against a real PostgreSQL (SW-7979): everything the
-- scripted tests in std/Postgres/ConnectionTests.sw say, asked of a
-- server. run.sh starts one, runs this twice and stops it:
--
--   $ stitchwort run conformance.sw -- PORT main
--   $ stitchwort run conformance.sw -- PORT stopped   (the server is stopped under it)
--
-- output.txt is what run.sh printed against PostgreSQL 18.7.
import Std (Clock, Duration, Entropy, IO, List, Nat, Net, Option, Postgres, Result, Text, Throw)
import Std.Postgres.Ended (Saved, Declined, NotSaved, NobodyKnows)

def settings (port: Nat): Postgres.Settings :=
  { address = { host = "127.0.0.1", port }, user = "desk", database = "desk" }

def rows (answer: Postgres.Answer): Text := "${answer.tag} ${answer.rows.map (.map (.getOr "null"))}"

def line (answer: Result (List Postgres.Answer) Postgres.Failure): Text := match answer with
  | Ok answers => (answers.map rows).joinWith "; "
  | Err failure => failure.describe

def ended: Postgres.Ended Text Text → Text
  | Saved value => "saved: ${value}"
  | Declined why => "declined: ${why}"
  | NotSaved why => "not saved: ${why.describe}"
  | NobodyKnows why => "nobody knows whether it was saved: ${why.describe}"

--| Runs `queries` in one write and prints how it went under `label`.
def show (label: Text) (connection: Postgres.Connection) (queries: List Postgres.Query):
    {Net, Clock, Entropy, IO} Postgres.Connection :=
  let (answer, after) := connection.run queries
  IO.print "${label}: ${line answer}"
  after

def plain (texts: List Text): List Postgres.Query := texts.map Postgres.Query.plain

--| Another connection, which is sent `texts` in one write and never
--| listened to: the server works through them while this program goes on.
def rival (port: Nat) (texts: List Text): {Net, Clock, Entropy, IO} () := match Postgres.connect (settings port) with
  | Err failure => IO.print "the rival can't connect: ${failure.describe}"
  | Ok connection =>
    match connection.socket, Postgres.Exchange.write (texts.map (text => (text, []))) with
      | Some socket, Some bytes =>
        let _ := Net.send (socket, [bytes], Duration.ofSeconds 1)
        ()
      | _, _ => IO.print "the rival has nothing to send"

--| Gives the seat to `who`, and says who had it.
def takeSeat (who: Text) (): {Postgres.Asking} Text :=
  let had :=
    (Postgres.Asking.ask (Postgres.Query.plain "select who from seats where id = 1")).rows.map (.map (.getOr "null"))
  let _ := Postgres.Asking.ask { text = "update seats set who = $1 where id = 1", values = [Some who] }
  "took the seat from ${had}"

--| Takes ada off call, unless nobody else is on: a rule over two rows,
--| which no constraint keeps. The pause leaves a rival time to do the same
--| for bob.
def offCall (): {Postgres.Asking, Throw Text} Text :=
  let onCall := (Postgres.Asking.ask (Postgres.Query.plain "select doctor from shifts where on_call")).rows.length
  if onCall < 2 then Throw.throw "nobody else is on call"
  let _ := Postgres.Asking.ask (Postgres.Query.plain "select pg_sleep(1.5)")
  let _ := Postgres.Asking.ask (Postgres.Query.plain "update shifts set on_call = false where doctor = 'ada'")
  "ada is off call, ${onCall} were on"

def book (who: Text) (): {Postgres.Asking, Throw Text} Text :=
  let _ := Postgres.Asking.ask { text = "insert into seats (id, who) values (2, $1)", values = [Some who] }
  let taken := (Postgres.Asking.ask (Postgres.Query.plain "select who from seats")).rows.length
  if 2 ≤ taken then Throw.throw "full, with ${taken} seats taken inside the transaction"
  "booked"

def scenarios (port: Nat) (start: Postgres.Connection): {Net, Clock, Entropy, IO} () :=
  IO.print "connected: server ${(start.server.lookup "server_version").getOr "?"}"
  let made :=
    show "create a table" start
      (plain ["drop table if exists seats, shifts",
        "create table seats (id int primary key, who text unique, note text)",
        "create table shifts (doctor text primary key, on_call boolean not null)",
        "insert into shifts values ('ada', true), ('bob', true)", "show transaction_isolation"])
  let inserted := show "insert, with values apart" made [
    {
      text = "insert into seats (id, who, note) values ($1, $2, $3)",
      values = [Some "1", Some "o'brien; drop table seats", None]
    }
  ]
  let read := show "read" inserted [{ text = "select id, who, note from seats where id = $1", values = [Some "1"] }]
  let asked := show "a clash, asked for: no row comes back" read [
    {
      text = "insert into seats (id, who) values ($1, $2) on conflict do nothing returning id",
      values = [Some "1", Some "cy"]
    }
  ]
  let clashed := show "a clash, not asked for" asked [
    { text = "insert into seats (id, who) values ($1, $2)", values = [Some "1", Some "cy"] }
  ]
  let usable := show "the connection afterwards" clashed (plain ["select count(*) from seats"])
  let wrong :=
    show "two statements, the second wrong: neither is saved" usable
      (plain ["insert into seats (id, who) values (7, 'dee')", "select 1 / 0"])
  let neither := show "and then" wrong (plain ["select count(*) from seats"])

  let (alone, afterAlone) := neither.transaction (tries := 3) (takeSeat "ada")
  IO.print "a transaction alone: ${ended alone}"
  let (refusal, afterRefusal) := afterAlone.transaction (tries := 3) (book "eve")
  IO.print "a transaction that refuses: ${ended refusal}"
  let kept := show "its insert was taken back" afterRefusal (plain ["select id, who from seats order by id"])

  rival port ["BEGIN ISOLATION LEVEL SERIALIZABLE", "update seats set who = 'rival' where id = 1", "select pg_sleep(1)",
    "COMMIT"]
  Clock.pause (Duration.ofMillis 300)
  let (contested, afterContest) := kept.transaction (tries := 3) (takeSeat "bea")
  IO.print "a transaction whose row a rival changes under it: ${ended contested}"
  let seat := show "the seat" afterContest (plain ["select who from seats where id = 1"])

  rival port ["BEGIN ISOLATION LEVEL SERIALIZABLE", "select doctor from shifts where on_call", "select pg_sleep(0.7)",
    "update shifts set on_call = false where doctor = 'bob'", "COMMIT"]
  Clock.pause (Duration.ofMillis 300)
  let (skew, afterSkew) := seat.transaction (tries := 3) offCall
  IO.print "two transactions that each read what the other writes: ${ended skew}"
  let shifts := show "on call" afterSkew (plain ["select doctor from shifts where on_call"])

  let others := "select count(*) from pg_stat_activity where datname = 'desk' and pid <> pg_backend_pid()"
  match Postgres.connect { settings port | replyWithin = Duration.ofSeconds 1 } with
    | Err failure => IO.print "the impatient connection: ${failure.describe}"
    | Ok impatient =>
      let late := show "a statement slower than the limit" impatient (plain ["select pg_sleep(3)"])
      let closed := show "that connection afterwards" late (plain ["select 1"])
      IO.print "open afterwards: ${closed.isOpen}"
  Clock.pause (Duration.ofSeconds 3)
  let before := show "other connections the server has (the two rivals)" shifts (plain [others])
  match Postgres.connect (settings port) with
    | Err failure => IO.print "a second connection: ${failure.describe}"
    | Ok second =>
      let both := show "with one more" before (plain [others])
      let gone := second.close
      Clock.pause (Duration.ofMillis 500)
      let after := show "after its close (open: ${gone.isOpen})" both (plain [others])
      let closedRun := show "a statement on the closed one" gone (plain ["select 1"])
      let last := after.close
      IO.print "closed: ${!last.isOpen ∧ !closedRun.isOpen}"
  match Postgres.connect { settings port | database = "nowhere" } with
    | Err failure => IO.print "a database that isn't there: ${failure.describe}"
    | Ok _ => IO.print "a database that isn't there: connected"
  match Postgres.connect { settings port | address = { host = "127.0.0.1", port = 1 } } with
    | Err failure => IO.print "a port nobody listens on: ${failure.describe}"
    | Ok _ => IO.print "a port nobody listens on: connected"

def stopped (port: Nat) (connection: Postgres.Connection): {Net, Clock, Entropy, IO} () :=
  let begun :=
    show "begin by hand, and a write" connection (plain ["BEGIN", "insert into seats (id, who) values (9, 'zed')"])
  IO.print "waiting to be stopped"
  let lost := show "the server stopped in mid-statement" begun (plain ["select pg_sleep(30)"])
  let after := show "that connection afterwards" lost (plain ["select 1"])
  IO.print "open afterwards: ${after.isOpen}"
  Clock.pause (Duration.ofSeconds 2)
  match Postgres.connect (settings port) with
    | Err failure => IO.print "connecting again: ${failure.describe}"
    | Ok _ => IO.print "connecting again: connected"

def main (): {IO} () := Entropy.system (() =>
  Net.real (() =>
    Clock.real (() =>
      match IO.args () with
        | [portText, mode] =>
          let port := portText.toNat.getOr 5432
          (match Postgres.connect (settings port) with
            | Err failure => IO.print "can't connect: ${failure.describe}"
            | Ok connection => if mode == "stopped" then stopped port connection else scenarios port connection)
        | _ => IO.print "usage: stitchwort run conformance.sw -- PORT main|stopped")))
