-- Many transactions through Sql.overPostgres against a scripted server, to
-- see that a finished transaction leaves nothing behind (SW-7999):
--   stitchwort run steady.sw -- sql COUNT      through Sql.overPostgres
--   stitchwort run steady.sw -- plain COUNT    the same script through Postgres.Connection.transaction
import Std (Bytes, Socket, Clock, Entropy, Fail, IO, Instant, List, Nat, Net, Postgres, Result, Sql, Text, Throw)
import Std.Sql.Answer (Cells)
import Std.Postgres.Status (Idle)
import Std.Postgres.Ended (Saved)

theorem kept ∀ (state after: ()) (saved: Ok state = (Ok after: Result () Sql.Clash)): after = state :=
  match state, after with | (), () => byComputing

def plain (text: Text): Sql.Statement := { text, values = [] }

def lastSeat (): {Sql (), Fail, Throw Text} Nat :=
  let taken := match Sql.ask (plain "select who from seats") with
    | Cells _ rows => rows.length
    | _ => 0
  if 1 ≤ taken then Throw.throw "no seats left"
  let insert: Sql.Write () := {
    steps = [{ statement = plain "insert into seats values ('ada')" }],
    apply = Ok,
    does = state => state,
    saves = kept
  }
  let _ := insert.save
  taken + 1

def bookings (done: Nat): (left: Nat) → {Sql (), Fail} Nat
  | Zero => done
  | Succ left =>
    match Throw.toResult (() => Sql.transaction lastSeat) with
      | Ok _ => bookings (done + 1) left
      | Err _ => bookings done left

def plainly (done: Nat) (connection: Postgres.Connection): (left: Nat) → {Net, Clock} Nat
  | Zero =>
    let _ := connection.close
    done
  | Succ left =>
    match connection.transaction (tries := 3) (Postgres.Tests.lastSeat "ada") with
      | (Saved _, after) => plainly (done + 1) after left
      | (_, after) => plainly done after left

def one: List Net.Exchange := [
  Postgres.Tests.hears Postgres.Tests.begin (Postgres.Tests.begun []),
  Postgres.Tests.hears Postgres.Tests.insert Postgres.Tests.inserted,
  Postgres.Tests.hears ["COMMIT"] [Postgres.Tests.did "COMMIT", Postgres.Tests.ready Idle]
]

--| A server that answers each write by what it hears, from a table, and
--| counts the writes it has no answer for: unlike a script, it costs the
--| same however long the conversation is.
def tabled (table: List Net.Exchange) (prog: () → {Net | e} a): {e} (a, Nat) :=
  let run: Bytes → Nat → {e} (a, Nat) :=
    handle prog() with
      | return result => waiting strange => (result, strange)
      | Net.connect _, resume => waiting strange => resume (Ok (Socket.fromNumber 0)) waiting strange
      | Net.send ask, resume => waiting strange =>
        let heard := Bytes.concat ask.snd.fst
        (match table.find (exchange => exchange.hears == heard) with
          | Some exchange =>
            resume
              (Ok ())
              (Bytes.concat [
                waiting,
                ..exchange.does.filterMap (match some
                  | Net.Step.Says bytes => bytes)
              ])
              strange
          | None => resume (Ok ()) waiting (strange + 1))
      | Net.receive _, resume => waiting strange =>
        if waiting.length == 0 then resume (Ok Net.Received.TimedOut) waiting strange
        else resume (Ok (Net.Received.Arrived waiting)) Bytes.empty strange
      | Net.close _, resume => waiting strange => resume () waiting strange
      | Net.sendWatching _, resume => waiting strange => resume (Err Net.Error.Stale) waiting (strange + 1)
      | Net.finishSending _, resume => waiting strange => resume () waiting strange
      | Net.askedToStop _, resume => waiting strange => resume False waiting strange
      | Net.stopListening _, resume => waiting strange => resume () waiting strange
      | Net.listen _, resume => waiting strange => resume (Err Net.Error.NotAllowed) waiting strange
      | Net.accept _, resume => waiting strange => resume (Err Net.Error.Stopping) waiting strange
  run Bytes.empty 0

def hello: Net.Exchange := {
  hears = Postgres.Tests.desk.startup.toBytes.getOr Bytes.empty,
  does = [Net.Step.Says Postgres.Tests.Real.startAnswered]
}

def main (): {IO} () := match IO.args () with
  | [which, number] =>
    let count := number.toNat.getOr 0
    let (done, strange) := Entropy.predictable 0 (() =>
      Clock.fixed (Instant.ofSeconds 0) (() =>
        tabled [hello, ..one] (() =>
          if which == "sql" then
            (Fail.toResult (() =>
                  Sql.overPostgres Postgres.Tests.desk { tables = [] } (tables := []) (() =>
                    bookings 0 count))).toOption.getOr 0
          else
            (match Postgres.connect Postgres.Tests.desk with
              | Ok connection => plainly 0 connection count
              | Err _ => 0))))
    IO.print "${done} transactions saved, ${strange} writes the server had no answer for"
  | _ => IO.print "usage: steady.sw -- sql|plain COUNT"
