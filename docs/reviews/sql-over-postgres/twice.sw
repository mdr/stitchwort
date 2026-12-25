-- A transaction that meets a conflict at COMMIT and runs again, with a
-- State and a recording handled between the handler and the transaction
-- (SW-7999): the continuation from Begin is resumed twice. Prints what the
-- std test "on a run again…" expects, on whichever runner runs it.
import Std (Clock, Entropy, Fail, IO, Instant, List, Nat, Net, Postgres, Result, Sql, State, Text, Throw)
import Std.Sql.Answer (Cells)
import Std.Postgres.Status (Idle)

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

def booking (): {Sql (), Fail} Text := match Throw.toResult (() => Sql.transaction lastSeat) with
  | Ok seat => "saved: seat ${seat}"
  | Err why => "declined: ${why}"

def noted (): {Sql (), Net, Clock, Fail} Text :=
  let (notes, said) := State.run ([]: List Text) (() =>
    State.modify (notes => notes ++ ["before"])
    let (asked, how) := Sql.recording booking
    State.modify (notes => notes ++ asked ++ ["after"])
    how)
  "${said}; ${notes.joinWith ", "}"

def script: List Net.Exchange := [
  Postgres.Tests.hello,
  ..Sql.Tests.connected,
  Postgres.Tests.hears Postgres.Tests.begin (Postgres.Tests.begun []),
  Postgres.Tests.hears Postgres.Tests.insert Postgres.Tests.inserted,
  Postgres.Tests.hears ["COMMIT"] (Postgres.Tests.conflict Idle),
  Postgres.Tests.hears Postgres.Tests.begin (Postgres.Tests.begun ["rival"]),
  Postgres.Tests.hears ["ROLLBACK TO SAVEPOINT body", "COMMIT"] [
    Postgres.Tests.did "ROLLBACK",
    Postgres.Tests.did "COMMIT",
    Postgres.Tests.ready Idle
  ],
  Postgres.Tests.goodbye
]

def main (): {IO} () :=
  let (said, left) := Entropy.predictable 0 (() =>
    Clock.fixed (Instant.ofSeconds 0) (() =>
      Net.expecting [script] (() =>
        match Fail.toResult (() => Sql.overPostgres Postgres.Tests.desk { tables = [] } (tables := []) noted) with
          | Ok said => said
          | Err why => "failed: ${why}")))
  IO.print "${said} (${left.length} unexpected)"
