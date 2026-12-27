import Sql.Kind (IntegerKind, TextKind)
import Sql.Answer (Cells)
import Postgres.Verdict (Conflict, Clash, Stays)
import Sql.Clash (Taken, CantHold, NotMade, Missing, StillUsed, CheckFails)
import Sql.Way (Kept)
import Sql.Wrong (Unreadable)
import Postgres.Status (Idle, InTransaction, FailedTransaction)
import Postgres.Failure (StatementRefused, Closed)

-- Tests of `Sql.overPostgres` (Sql/OverPostgres.sw) against scripted
-- servers, as Postgres/ConnectionTests.sw tests the connection: each says
-- what the server is to hear, byte for byte, and what it answers, and ends
-- by comparing where the handler left that script with nowhere. The
-- statements are written by hand here, so that the scripts can be read;
-- examples/accept/sql-service.sw has the library's own statements, and
-- docs/reviews/postgres-conformance runs it against a real server.

def Sql.Tests.plain (text: Text): Sql.Statement := { text, values = [] }

--| A write that is always saved leaves the model as it was: the law the
--| writes of these tests owe.
theorem Sql.Tests.kept ∀ (state after: ()) (saved: Ok state = (Ok after: Result () Sql.Clash)): after = state :=
  match state, after with | (), () => byComputing

--| A write of these statements, which never clashes.
def Sql.Tests.writing (texts: List Text): Sql.Write () := {
  steps = texts.map (text => { statement = Sql.Tests.plain text }),
  apply = Ok,
  does = state => state,
  saves = Sql.Tests.kept
}

--| How a write ended, in a line.
def Sql.Tests.how: (saved: Result () Sql.Clash) → Text
  | Ok _ => "saved"
  | Err clash => "refused: ${clash}"

--| How many rows the statement gave.
def Sql.Tests.count (text: Text): {Sql (), Fail} Nat := match Sql.ask (Sql.Tests.plain text) with
  | Cells _ rows => rows.length
  | Sql.Answer.Broken why => Fail.fail why
  | _ => Fail.fail "the model answered"

--| Books the last seat for ada: refuses if one is taken.
def Sql.Tests.lastSeat (): {Sql (), Fail, Throw Text} Nat :=
  let taken := Sql.Tests.count "select who from seats"
  if 1 ≤ taken then Throw.throw "no seats left"
  let _ := (Sql.Tests.writing ["insert into seats values ('ada')"]).save
  taken + 1

--| The booking as one transaction, and how it ended in a line.
def Sql.Tests.booking (): {Sql (), Fail} Text := match Throw.toResult (() => Sql.transaction Sql.Tests.lastSeat) with
  | Ok seat => "saved: seat ${seat}"
  | Err why => "declined: ${why}"

--| A server that says how the connection is set.
def Sql.Tests.set (level zone style: Text): Net.Exchange :=
  Postgres.Tests.hears Sql.Door.asked
    ([[level], [zone], [style]].map Postgres.Tests.gave ++ [Postgres.Tests.ready Idle])

--| What every new connection is asked before it is used, and a server
--| that passes: serializable, its times in UTC and ISO's form, and no tables, as the schema of these
--| tests says.
def Sql.Tests.checked: List Net.Exchange := [
  Sql.Tests.set "serializable" "UTC" "ISO, MDY",
  Postgres.Tests.hears
    (Sql.Migrate.catalogueQueries ++ Sql.Verify.queries)
    ((Sql.Migrate.catalogueQueries ++ Sql.Verify.queries).map (_ => Postgres.Tests.gave [])
      ++ [Postgres.Tests.ready Idle])
]

--| A server told to end a statement after five seconds: `limit` holds,
--| which was its own, a lower one, if `lower` is `t`.
def Sql.Tests.limits (limit lower: Text): Net.Exchange := Postgres.Tests.hears [(Sql.Door.limiting 5000).text] [
  Sql.Verify.Tests.answer [[limit, lower]],
  Postgres.Tests.ready Idle
]

--| How every connection that is used begins, after its sign-in.
def Sql.Tests.connected: List Net.Exchange := Sql.Tests.checked ++ [Sql.Tests.limits "5s" "f"]

--| Runs `prog` over a connection to a server that keeps to `script` after
--| the start: what `prog` gave or how the handler failed, and where the
--| script was left (nowhere, if it was kept to and goodbye said).
def Sql.Tests.talk (tries: Nat) (script: List Net.Exchange) (prog: () → {Sql (), Net, Clock, Fail} Text):
    (Text, List Net.Unexpected) :=
  Sql.Tests.talks tries [script] prog

--| [`Sql.Tests.talk`] with a script for each connection the handler
--| makes, in turn; a connection past the last is refused.
def Sql.Tests.talks (tries: Nat) (scripts: List (List Net.Exchange)) (prog: () → {Sql (), Net, Clock, Fail} Text):
    (Text, List Net.Unexpected) :=
  Entropy.predictable 0 (() =>
    Clock.fixed (Instant.ofSeconds 0) (() =>
      Net.expecting (scripts.map (script => [Postgres.Tests.hello, ..Sql.Tests.connected] ++ script)) (() =>
        match Fail.toResult (() =>
          Sql.overPostgres Postgres.Tests.desk { tables = [] } (tries := tries) (tables := []) prog) with
          | Ok said => said
          | Err why => "failed: ${why}")))

--| What `prog` gave, or how it failed, in a line: for a program that
--| goes on after a failure.
def Sql.Tests.trying (prog: () → {Sql (), Fail} Text): {Sql ()} Text := match Fail.toResult prog with
  | Ok said => said
  | Err why => "failed: ${why}"

def Sql.Tests.seats: Net.Exchange :=
  Postgres.Tests.hears ["select who from seats"] [Postgres.Tests.gave ["ada", "bob"], Postgres.Tests.ready Idle]

def Sql.Tests.committed: Net.Exchange :=
  Postgres.Tests.hears ["COMMIT"] [Postgres.Tests.did "COMMIT", Postgres.Tests.ready Idle]

def Sql.Tests.rolledBack: Net.Exchange :=
  Postgres.Tests.hears ["ROLLBACK"] [Postgres.Tests.did "ROLLBACK", Postgres.Tests.ready Idle]

def Sql.Tests.declined: Net.Exchange := Postgres.Tests.hears ["ROLLBACK TO SAVEPOINT body", "COMMIT"] [
  Postgres.Tests.did "ROLLBACK",
  Postgres.Tests.did "COMMIT",
  Postgres.Tests.ready Idle
]

test "Sql.overPostgres: a transaction with nobody else about is one write more than its statements" :=
  Sql.Tests.talk 3
    [
      Postgres.Tests.hears Postgres.Tests.begin (Postgres.Tests.begun []),
      Postgres.Tests.hears Postgres.Tests.insert Postgres.Tests.inserted,
      Sql.Tests.committed,
      Postgres.Tests.goodbye
    ]
    Sql.Tests.booking
    == ("saved: seat 1", [])

test "Sql.overPostgres: a conflict at a statement rolls back and runs the body again, which may then refuse" :=
  Sql.Tests.talk 3
    [
      Postgres.Tests.hears Postgres.Tests.begin (Postgres.Tests.begun []),
      Postgres.Tests.hears Postgres.Tests.insert (Postgres.Tests.conflict FailedTransaction),
      Sql.Tests.rolledBack,
      Postgres.Tests.hears Postgres.Tests.begin (Postgres.Tests.begun ["rival"]),
      Sql.Tests.declined,
      Postgres.Tests.goodbye
    ]
    Sql.Tests.booking
    == ("declined: no seats left", [])

test "Sql.overPostgres: a conflict at COMMIT sends no ROLLBACK and runs the body again" :=
  Sql.Tests.talk 3
    [
      Postgres.Tests.hears Postgres.Tests.begin (Postgres.Tests.begun []),
      Postgres.Tests.hears Postgres.Tests.insert Postgres.Tests.inserted,
      Postgres.Tests.hears ["COMMIT"] (Postgres.Tests.conflict Idle),
      Postgres.Tests.hears Postgres.Tests.begin (Postgres.Tests.begun []),
      Postgres.Tests.hears Postgres.Tests.insert Postgres.Tests.inserted,
      Sql.Tests.committed,
      Postgres.Tests.goodbye
    ]
    Sql.Tests.booking
    == ("saved: seat 1", [])

test "Sql.overPostgres: a refusal is believed only once committed, and a conflict there runs the body again" :=
  Sql.Tests.talk 3
    [
      Postgres.Tests.hears Postgres.Tests.begin (Postgres.Tests.begun ["rival"]),
      Postgres.Tests.hears ["ROLLBACK TO SAVEPOINT body", "COMMIT"] [
        Postgres.Tests.did "ROLLBACK",
        Postgres.Tests.erred "40001",
        Postgres.Tests.ready Idle
      ],
      Postgres.Tests.hears Postgres.Tests.begin (Postgres.Tests.begun []),
      Postgres.Tests.hears Postgres.Tests.insert Postgres.Tests.inserted,
      Sql.Tests.committed,
      Postgres.Tests.goodbye
    ]
    Sql.Tests.booking
    == ("saved: seat 1", [])

test "Sql.overPostgres: a conflict on every try is a Fail where the transaction stands, saying nothing was saved" :=
  Sql.Tests.talk 2
    [
      Postgres.Tests.hears Postgres.Tests.begin (Postgres.Tests.conflict FailedTransaction),
      Sql.Tests.rolledBack,
      Postgres.Tests.hears Postgres.Tests.begin (Postgres.Tests.begun []),
      Postgres.Tests.hears Postgres.Tests.insert [Postgres.Tests.erred "40P01", Postgres.Tests.ready FailedTransaction],
      Sql.Tests.rolledBack,
      Postgres.Tests.goodbye
    ]
    Sql.Tests.booking
    == (
      "failed: the transaction was tried 2 times and met a conflict or lost the connection each time; nothing of it was saved (`Sql.overPostgres` takes `(tries := n)` for more)",
      []
    )

--| [`Sql.Tests.booking`] with a refusal for when the database is busy.
def Sql.Tests.bookingOrBusy (): {Sql (), Fail} Text :=
  match Throw.toResult (() => Sql.transaction (busy := (why: Text) => "busy, ${why}") Sql.Tests.lastSeat) with
    | Ok seat => "saved: seat ${seat}"
    | Err why => "declined: ${why}"

--| One try of [`Sql.Tests.booking`] that meets another transaction.
def Sql.Tests.clashing: List Net.Exchange :=
  [Postgres.Tests.hears Postgres.Tests.begin (Postgres.Tests.conflict FailedTransaction), Sql.Tests.rolledBack]

test "Sql.overPostgres: a conflict on every try is the refusal `busy` makes, and the next transaction is as any" :=
  Sql.Tests.talk 2
    (Sql.Tests.clashing
      ++ Sql.Tests.clashing
      ++ [
        Postgres.Tests.hears Postgres.Tests.begin (Postgres.Tests.begun []),
        Postgres.Tests.hears Postgres.Tests.insert Postgres.Tests.inserted,
        Sql.Tests.committed,
        Postgres.Tests.goodbye
      ])
    (() => "${Sql.Tests.bookingOrBusy ()}; ${Sql.Tests.bookingOrBusy ()}")
    == (
      "declined: busy, the transaction was tried 2 times and met a conflict or lost the connection each time; nothing of it was saved (`Sql.overPostgres` takes `(tries := n)` for more); saved: seat 1",
      []
    )

test "Sql.overPostgres: a write alone that meets a conflict on every try fails, and in a transaction with a `busy` is refused as that says" :=
  let write := Sql.Tests.writing ["insert into seats values ('ada')"]
  let opened := ["BEGIN ISOLATION LEVEL SERIALIZABLE", "SAVEPOINT body", "insert into seats values ('ada')"]
  let within := [Postgres.Tests.hears opened (Postgres.Tests.conflict FailedTransaction), Sql.Tests.rolledBack]
  let alone := Postgres.Tests.hears Postgres.Tests.insert (Postgres.Tests.conflict Idle)
  Sql.Tests.talk 2 ([alone, alone] ++ within ++ within ++ [Postgres.Tests.goodbye]) (() =>
    let failed := Sql.Tests.trying (() => Sql.Tests.how write.save)
    let refused := match Throw.toResult (() => Sql.transaction (busy := (why: Text) => "busy") (() => write.save)) with
      | Ok saved => Sql.Tests.how saved
      | Err why => why
    "${failed.startsWith "failed: the statement was tried 2 times"}, ${refused}")
    == ("True, busy", [])

--| How long `prog` was made to wait, in microseconds, by a server that
--| keeps to `script`, and the next random byte after it: from 128 on, so
--| that a wait is just over half of the longest there can be.
def Sql.Tests.waited (tries: Nat) (script: List Net.Exchange): (Text, Nat, List Nat) := Entropy.predictable 128 (() =>
  Clock.fixed (Instant.ofSeconds 0) (() =>
    let (said, _) :=
      Net.expecting [[Postgres.Tests.hello, ..Sql.Tests.connected] ++ script ++ [Postgres.Tests.goodbye]] (() =>
        match Fail.toResult (() =>
          Sql.overPostgres
            [db := ()]
            Postgres.Tests.desk
            { tables = [] }
            (tries := tries)
            (tables := [])
            Sql.Tests.bookingOrBusy) with
          | Ok said => said
          | Err why => "failed: ${why}")
    (said, (Clock.elapsed ()).toMicros, ((Entropy.bytes 1).map .toNats).getOr [])))

--| The booking saved, with nobody else about.
def Sql.Tests.booked: List Net.Exchange := [
  Postgres.Tests.hears Postgres.Tests.begin (Postgres.Tests.begun []),
  Postgres.Tests.hears Postgres.Tests.insert Postgres.Tests.inserted,
  Sql.Tests.committed
]

test "Sql.overPostgres: the third conflict and those after wait a random part of a time that doubles, and the last not at all" :=
  let conflicts := (count: Nat) => (List.range 0 count).flatMap (_ => Sql.Tests.clashing)
  Sql.Tests.waited 5 Sql.Tests.booked == ("saved: seat 1", 0, [128])
    ∧ Sql.Tests.waited 5 (conflicts 2 ++ Sql.Tests.booked) == ("saved: seat 1", 0, [128])
    -- The bytes 128 and 129, then 130 and 131.
    ∧ Sql.Tests.waited 5 (conflicts 4 ++ Sql.Tests.booked)
      == ("saved: seat 1", 2000 * 32897 / 65536 + 4000 * 33411 / 65536, [132])
    ∧ (Sql.Tests.waited 3 (conflicts 3)).snd == (0, [128])
    ∧ (List.range 1 10).map Sql.Live.longest == [0, 0, 2000, 4000, 8000, 16000, 16000, 16000, 16000]

test "Sql.overPostgres: a lost connection is made again twice at most for one transaction or statement, whatever `tries` says" :=
  let hangsUp := (text: List Text) => [Postgres.Tests.on text [Net.Step.HangsUp]]
  let lost := hangsUp Postgres.Tests.begin
  let gone := hangsUp ["select who from seats"]
  let count := () => "${Sql.Tests.count "select who from seats"} seats"
  (Sql.Tests.talks 9 [lost, lost, Sql.Tests.booked ++ [Postgres.Tests.goodbye]] Sql.Tests.booking).fst
    == "saved: seat 1"
    ∧ (Sql.Tests.talks 9 [lost, lost, lost, Sql.Tests.booked ++ [Postgres.Tests.goodbye]] Sql.Tests.booking).fst
      == "failed: the database failed inside a transaction, and nothing of it was saved: the connection was lost: the server hung up"
    ∧ (Sql.Tests.talks 9 [gone, gone, gone, [Sql.Tests.seats, Postgres.Tests.goodbye]] count).fst
      == "failed: a statement was tried 3 times, and the last time: the connection was lost: the server hung up"

test "Sql.overPostgres: `busy` isn't said when the last try lost the connection, no connection can be made, or a statement is refused" :=
  let hangsUp := [Postgres.Tests.on Postgres.Tests.begin [Net.Step.HangsUp]]
  let how := (tries: Nat) (scripts: List (List Net.Exchange)) =>
    let (said, left) := Sql.Tests.talks tries scripts (() => Sql.Tests.trying Sql.Tests.bookingOrBusy)
    (
      if said.startsWith "declined: busy" then "busy"
      else if said.startsWith "failed: " then "failed"
      else said,
      left
    )
  -- Lost on the last try, when a connection could be had; lost first, and a conflict last.
  how 2 [Sql.Tests.clashing ++ hangsUp] == ("failed", [])
    ∧ how 2 [hangsUp, Sql.Tests.clashing ++ [Postgres.Tests.goodbye]] == ("busy", [])
    -- Lost, and no connection to be had: then at a `Begin`, with the connection already gone.
    ∧ how 2 [hangsUp] == ("failed", [])
    ∧ (Sql.Tests.talks 2 [hangsUp] (() =>
          let _ := Sql.Tests.trying Sql.Tests.bookingOrBusy
          Sql.Tests.trying Sql.Tests.bookingOrBusy)).fst.startsWith "failed: can't reach the database"
    ∧ how 2 [
      [
        Postgres.Tests.hears Postgres.Tests.begin [
          Postgres.Tests.erred "42P01",
          Postgres.Tests.ready FailedTransaction
        ],
        Sql.Tests.rolledBack,
        Postgres.Tests.goodbye
      ]
    ]
      == ("failed", [])

test "Sql.overPostgres: a COMMIT whose answer is lost is a Fail that says nobody knows, and is never run again" :=
  Sql.Tests.talk 3
    [
      Postgres.Tests.hears Postgres.Tests.begin (Postgres.Tests.begun []),
      Postgres.Tests.hears Postgres.Tests.insert Postgres.Tests.inserted,
      Postgres.Tests.on ["COMMIT"] [Net.Step.HangsUp]
    ]
    Sql.Tests.booking
    == (
      "failed: the connection was lost while committing, and nobody knows whether the transaction was saved: the server hung up",
      []
    )

test "Sql.overPostgres: a connection lost before COMMIT, and any error but a conflict, saved nothing and say so" :=
  Sql.Tests.talk 3
    [
      Postgres.Tests.hears Postgres.Tests.begin (Postgres.Tests.begun []),
      Postgres.Tests.on Postgres.Tests.insert [Net.Step.HangsUp]
    ]
    Sql.Tests.booking
    == (
      "failed: the database failed inside a transaction, and nothing of it was saved: the connection was lost: the server hung up",
      []
    )
    ∧ Sql.Tests.talk 3
      [
        Postgres.Tests.hears Postgres.Tests.begin (Postgres.Tests.begun []),
        Postgres.Tests.hears Postgres.Tests.insert [
          Postgres.Tests.erred "23514",
          Postgres.Tests.ready FailedTransaction
        ],
        Sql.Tests.rolledBack,
        Postgres.Tests.goodbye
      ]
      Sql.Tests.booking
      == ("failed: the database failed inside a transaction, and nothing of it was saved: error 23514", [])

--| What a program does with a server that sets the limit so and ends its
--| statement at it, in a transaction and then outside one.
def Sql.Tests.overrunning (limit lower: Text): (Text, List Net.Unexpected) :=
  let ended := (status: Postgres.Status) => [Postgres.Tests.erred "57014", Postgres.Tests.ready status]
  Entropy.predictable 0 (() =>
    Clock.fixed (Instant.ofSeconds 0) (() =>
      Net.expecting
        [
          [Postgres.Tests.hello, ..Sql.Tests.checked]
            ++ [
              Sql.Tests.limits limit lower,
              Postgres.Tests.hears Postgres.Tests.begin (Postgres.Tests.begun []),
              Postgres.Tests.hears Postgres.Tests.insert (ended FailedTransaction),
              Sql.Tests.rolledBack,
              Postgres.Tests.hears Postgres.Tests.insert (ended Idle),
              Postgres.Tests.goodbye
            ]
        ]
        (() =>
          match Fail.toResult (() =>
            Sql.overPostgres [db := ()] Postgres.Tests.desk { tables = [] } (tables := []) (() =>
              let alone := () => Sql.Tests.how (Sql.Tests.writing ["insert into seats values ('ada')"]).save
              "${Sql.Tests.trying Sql.Tests.bookingOrBusy}\n${Sql.Tests.trying alone}")) with
            | Ok said => said
            | Err why => "failed: ${why}")))

test "Sql.overPostgres: a statement that reaches the limit fails, naming the limit and whose it is, and is not sent again" :=
  let own :=
    "a statement took longer than 5s, waiting for other connections included, or somebody cancelled it (`Sql.overPostgres` takes `(statementWithin := …)` for more)"
  let lower :=
    "a statement took longer than 2s, waiting for other connections included, or somebody cancelled it (the limit is the database's own `statement_timeout`, for this user or for all)"
  let said := (why: Text) =>
    "failed: the database failed inside a transaction, and nothing of it was saved: ${why}\nfailed: ${why}; nothing of it was saved"
  Sql.Tests.overrunning "5s" "f" == (said own, []) ∧ Sql.Tests.overrunning "2s" "t" == (said lower, [])

test "Sql.overPostgres: with a limit of zero a connection is told none" :=
  Entropy.predictable 0 (() =>
    Clock.fixed (Instant.ofSeconds 0) (() =>
      Net.expecting [[Postgres.Tests.hello, ..Sql.Tests.checked] ++ [Postgres.Tests.goodbye]] (() =>
        Fail.toResult (() =>
          Sql.overPostgres
            [db := ()]
            Postgres.Tests.desk
            { tables = [] }
            (statementWithin := Duration.ofSeconds 0)
            (tables := [])
            (() => "started")))))
    == (Ok "started", [])

--| One run of the booking whose insert a constraint refuses.
def Sql.Tests.clashed (code: Text): List Net.Exchange := [
  Postgres.Tests.hears Postgres.Tests.begin (Postgres.Tests.begun []),
  Postgres.Tests.hears Postgres.Tests.insert [Postgres.Tests.erred code, Postgres.Tests.ready FailedTransaction],
  Sql.Tests.rolledBack
]

test "Sql.overPostgres: a unique or an exclusion constraint's error runs the body again, which may then see the row" :=
  let script := (code: Text) =>
    Sql.Tests.clashed code
      ++ [
        Postgres.Tests.hears Postgres.Tests.begin (Postgres.Tests.begun ["rival"]),
        Sql.Tests.declined,
        Postgres.Tests.goodbye
      ]
  Sql.Tests.talk 3 (script "23505") Sql.Tests.booking == ("declined: no seats left", [])
    ∧ Sql.Tests.talk 3 (script "23P01") Sql.Tests.booking == ("declined: no seats left", [])

test "Sql.overPostgres: such an error at COMMIT, from a constraint checked only there, runs the body again" :=
  Sql.Tests.talk 3
    [
      Postgres.Tests.hears Postgres.Tests.begin (Postgres.Tests.begun []),
      Postgres.Tests.hears Postgres.Tests.insert Postgres.Tests.inserted,
      Postgres.Tests.hears ["COMMIT"] [Postgres.Tests.erred "23505", Postgres.Tests.ready Idle],
      Postgres.Tests.hears Postgres.Tests.begin (Postgres.Tests.begun ["rival"]),
      Sql.Tests.declined,
      Postgres.Tests.goodbye
    ]
    Sql.Tests.booking
    == ("declined: no seats left", [])

test "Sql.overPostgres: such an error is run again twice at most, with no wait, whatever `tries` says; conflicts between don't count" :=
  let refused := Sql.Tests.clashed "23P01"
  Sql.Tests.waited 9 (refused ++ refused ++ refused)
    == ("failed: the database failed inside a transaction, and nothing of it was saved: error 23P01", 0, [128])
    ∧ (Sql.Tests.waited 9 (refused ++ Sql.Tests.clashing ++ refused ++ refused)).fst
      == "failed: the database failed inside a transaction, and nothing of it was saved: error 23P01"

test "Sql.overPostgres: such an error on every try is told as it is after the last" :=
  Sql.Tests.talk 2
    (Sql.Tests.clashed "23P01" ++ Sql.Tests.clashed "23P01" ++ [Postgres.Tests.goodbye])
    Sql.Tests.booking
    == ("failed: the database failed inside a transaction, and nothing of it was saved: error 23P01", [])

--| Reads, then fails: the transaction's body fails with `Fail`.
def Sql.Tests.failing (): {Sql (), Fail, Throw Text} Nat :=
  let taken := Sql.Tests.count "select who from seats"
  Fail.fail "${taken} taken, and something else went wrong"

test "Sql.overPostgres: a Fail in the body takes the transaction back, and then carries on as the program's" :=
  Sql.Tests.talk 3
    [
      Postgres.Tests.hears Postgres.Tests.begin (Postgres.Tests.begun ["rival"]),
      Sql.Tests.declined,
      Postgres.Tests.goodbye
    ]
    (() =>
      match Throw.toResult (() => Sql.transaction Sql.Tests.failing) with
        | Ok _ => "saved"
        | Err why => why)
    == ("failed: 1 taken, and something else went wrong", [])

--| A read whose answer never reads, as when a column holds what the
--| program's type can't.
def Sql.Tests.unreadable: Sql.Reading () Nat :=
  { statement = Sql.Tests.plain "select id from parcels", means = _ _ => 0, read = _ _ => Err Sql.Tests.unread }

--| Saves, reads what doesn't read, catches that, and then does `next`.
def Sql.Tests.catching (next: () → {Sql (), Fail, Throw Text} Nat) (): {Sql (), Fail} Text :=
  match Throw.toResult (() =>
    Sql.transaction (() =>
      let _ := (Sql.Tests.writing Postgres.Tests.insert).save
      match Fail.toResult (() => Sql.Tests.unreadable.fetch) with
        | Ok found => found
        | Err _ => next ())) with
    | Ok seat => "saved: seat ${seat}"
    | Err why => "declined: ${why}"

--| How a transaction with a read that didn't read in it ends.
def Sql.Tests.spoiled: Text :=
  "failed: nothing of the transaction was saved: the database's answer doesn't read: ${Sql.Tests.unread.words}"

test "Sql.overPostgres: a read whose answer doesn't read breaks its transaction, whatever the body does after catching it" :=
  let script := [
    Postgres.Tests.hears (Sql.Tests.opened ++ Postgres.Tests.insert) (Sql.Tests.openedSaid ++ Postgres.Tests.inserted),
    Postgres.Tests.hears ["select id from parcels"] [Postgres.Tests.gave ["-5"], Postgres.Tests.ready InTransaction],
    Sql.Tests.rolledBack,
    Postgres.Tests.goodbye
  ]
  -- It returns, refuses, saves once more, or opens a transaction of its own: nothing more is sent.
  Sql.Tests.talk 3 script (Sql.Tests.catching (() => 1)) == (Sql.Tests.spoiled, [])
    ∧ Sql.Tests.talk 3 script (Sql.Tests.catching (() => Throw.throw "seen")) == (Sql.Tests.spoiled, [])
    ∧ Sql.Tests.talk 3 script
      (Sql.Tests.catching (() =>
        let _ := Fail.toResult (() => (Sql.Tests.writing Postgres.Tests.insert).save)
        1))
      == (Sql.Tests.spoiled, [])
    ∧ Sql.Tests.talk 3 script
      (Sql.Tests.catching (() =>
        let _ := Fail.toResult (() => Sql.transaction Sql.Tests.lastSeat)
        1))
      == (Sql.Tests.spoiled, [])

test "Sql.overPostgres: a read whose answer doesn't read, outside a transaction, breaks nothing after it" :=
  Sql.Tests.talk 3
    [
      Postgres.Tests.hears ["select id from parcels"] [Postgres.Tests.gave ["-5"], Postgres.Tests.ready Idle],
      Postgres.Tests.hears Postgres.Tests.begin (Postgres.Tests.begun []),
      Postgres.Tests.hears Postgres.Tests.insert Postgres.Tests.inserted,
      Sql.Tests.committed,
      Postgres.Tests.goodbye
    ]
    (() =>
      match Fail.toResult (() => Sql.Tests.unreadable.fetch) with
        | Ok _ => "it read"
        | Err why => "${why}; ${Sql.Tests.booking ()}")
    == ("the database's answer doesn't read: ${Sql.Tests.unread.words}; saved: seat 1", [])

test "Sql.overPostgres: a transaction that asks nothing sends nothing" :=
  Sql.Tests.talk 3 [Postgres.Tests.goodbye] (() =>
    match Throw.toResult (() => Sql.transaction ((() => 4): () → {Sql (), Fail, Throw Text} Nat)) with
      | Ok four => "${four}"
      | Err why => why)
    == ("4", [])

test "Sql.overPostgres: the program draws random bytes of its own, from the handler round it all" :=
  Entropy.predictable 0 (() =>
    Clock.fixed (Instant.ofSeconds 0) (() =>
      Net.expecting [[Postgres.Tests.hello, ..Sql.Tests.connected] ++ [Postgres.Tests.goodbye]] (() =>
        Fail.toResult (() =>
          Sql.overPostgres [db := ()] Postgres.Tests.desk { tables = [] } (tables := []) (() =>
            match Entropy.bytes 4 with
              | Some token => "a token of ${token.length} bytes: ${Crypto.hex token}"
              | None => "no token")))))
    == (Ok "a token of 4 bytes: 00010203", [])

--| What the program did, noted in a `State` of its own handled between
--| the handler and the transaction, with the booking between two notes.
def Sql.Tests.noted (): {Sql (), Net, Clock, Fail} Text :=
  let (notes, said) := State.run ([]: List Text) (() =>
    State.modify (notes => notes ++ ["before"])
    let (asked, how) := Sql.recording Sql.Tests.booking
    State.modify (notes => notes ++ asked ++ ["after"])
    how)
  "${said}; ${notes.joinWith ", "}"

test "Sql.overPostgres: on a run again, what is handled between the handler and the transaction is as it was at Begin" :=
  Sql.Tests.talk 3
    [
      Postgres.Tests.hears Postgres.Tests.begin (Postgres.Tests.begun []),
      Postgres.Tests.hears Postgres.Tests.insert Postgres.Tests.inserted,
      Postgres.Tests.hears ["COMMIT"] (Postgres.Tests.conflict Idle),
      Postgres.Tests.hears Postgres.Tests.begin (Postgres.Tests.begun ["rival"]),
      Sql.Tests.declined,
      Postgres.Tests.goodbye
    ]
    Sql.Tests.noted
    == ("declined: no seats left; before, begin, select who from seats, take back, after", [])

test "Sql.overPostgres: a statement outside a transaction that meets a conflict is sent again" :=
  Sql.Tests.talk 3
    [
      Postgres.Tests.hears ["select who from seats"] (Postgres.Tests.conflict Idle),
      Postgres.Tests.hears ["select who from seats"] [Postgres.Tests.gave ["ada", "bob"], Postgres.Tests.ready Idle],
      Postgres.Tests.hears Postgres.Tests.insert (Postgres.Tests.conflict Idle),
      Postgres.Tests.hears Postgres.Tests.insert [Postgres.Tests.did "INSERT 0 1", Postgres.Tests.ready Idle],
      Postgres.Tests.goodbye
    ]
    (() =>
      let seats := Sql.Tests.count "select who from seats"
      let saved := (Sql.Tests.writing ["insert into seats values ('ada')"]).save
      "${seats} seats, ${saved.isOk}")
    == ("2 seats, True", [])
    ∧ Sql.Tests.talk 2
      [
        Postgres.Tests.hears ["select who from seats"] (Postgres.Tests.conflict Idle),
        Postgres.Tests.hears ["select who from seats"] (Postgres.Tests.conflict Idle),
        Postgres.Tests.goodbye
      ]
      (() => "${Sql.Tests.count "select who from seats"}")
      == (
        "failed: the statement was tried 2 times and met a conflict or lost the connection each time; nothing of it was saved (`Sql.overPostgres` takes `(tries := n)` for more)",
        []
      )

--| A write of two steps, the second of which asks for its clash: no row
--| back means the seat was taken.
def Sql.Tests.twoSteps: Sql.Write () := {
  steps = [
    { statement = Sql.Tests.plain "insert into seats values ('ada')" },
    {
      statement = Sql.Tests.plain "insert into seats values ('bob') on conflict do nothing returning who",
      noRow = Some (Taken "seats")
    }
  ],
  apply = Ok,
  does = state => state,
  saves = Sql.Tests.kept
}

def Sql.Tests.secondStep: List Text := ["insert into seats values ('bob') on conflict do nothing returning who"]

test "Sql.overPostgres: a write of several steps outside a transaction is one of its own, and a clash takes back the steps before it" :=
  Sql.Tests.talk 3
    [
      Postgres.Tests.hears
        ["BEGIN ISOLATION LEVEL SERIALIZABLE", "SAVEPOINT body", "insert into seats values ('ada')"]
        [
          Postgres.Tests.did "BEGIN",
          Postgres.Tests.did "SAVEPOINT",
          Postgres.Tests.did "INSERT 0 1",
          Postgres.Tests.ready InTransaction
        ],
      Postgres.Tests.hears Sql.Tests.secondStep [Postgres.Tests.gave [], Postgres.Tests.ready InTransaction],
      Sql.Tests.declined,
      Postgres.Tests.goodbye
    ]
    (() => Sql.Tests.how Sql.Tests.twoSteps.save)
    == ("refused: Taken \"seats\"", [])

--| A write that has the program judge the rows it read: a guest among them
--| refuses it. `judges` is how, which a write that asks has to say.
def Sql.Tests.judging (judges: List Sql.Judge): Sql.Write () := {
  steps = [
    { statement = Sql.Tests.plain "select who from seats", judged = True },
    { statement = Sql.Tests.plain "update seats set who = 'ada'" }
  ],
  apply = Ok,
  does = state => state,
  saves = Sql.Tests.kept,
  judges
}

def Sql.Tests.noGuest: Sql.Judge :=
  { of = heading rows => Ok (if [Some "guest"] ∈ rows then Some (CheckFails "seats" "no_guest") else None) }

def Sql.Tests.judgedRead (rows: List Text): Net.Exchange :=
  Postgres.Tests.hears ["BEGIN ISOLATION LEVEL SERIALIZABLE", "SAVEPOINT body", "select who from seats"] [
    Postgres.Tests.did "BEGIN",
    Postgres.Tests.did "SAVEPOINT",
    Postgres.Tests.gave rows,
    Postgres.Tests.ready InTransaction
  ]

test "Sql.overPostgres: the program judges the rows a write would change before it writes" :=
  Sql.Tests.talk 3 [Sql.Tests.judgedRead ["ada", "guest"], Sql.Tests.declined, Postgres.Tests.goodbye] (() =>
    Sql.Tests.how (Sql.Tests.judging [Sql.Tests.noGuest]).save)
    == ("refused: CheckFails \"seats\" \"no_guest\"", [])
    ∧ Sql.Tests.talk 3
      [
        Sql.Tests.judgedRead ["ada"],
        Postgres.Tests.hears ["update seats set who = 'ada'"] [
          Postgres.Tests.did "UPDATE 1",
          Postgres.Tests.ready InTransaction
        ],
        Sql.Tests.committed,
        Postgres.Tests.goodbye
      ]
      (() => Sql.Tests.how (Sql.Tests.judging [Sql.Tests.noGuest]).save)
      == ("saved", [])

test "Sql.overPostgres: a write that asks for rows to judge and doesn't say how is not sent on" :=
  Sql.Tests.talk 3 [Sql.Tests.judgedRead ["ada"], Sql.Tests.rolledBack, Postgres.Tests.goodbye] (() =>
    Sql.Tests.trying (() => Sql.Tests.how (Sql.Tests.judging []).save))
    |> .fst
    |> .contains "a write asks for rows to judge and doesn't say how"

test "Sql.overPostgres: a write refused before anything is sent sends nothing" :=
  Sql.Tests.talk 3 [Postgres.Tests.goodbye] (() =>
    Sql.Tests.how
      ({
        steps = [],
        refused = Some (Taken "seats"),
        apply = Ok,
        does = state => state,
        saves = Sql.Tests.kept
      }: Sql.Write ()).save)
    == ("refused: Taken \"seats\"", [])

test "Sql.overPostgres: inside a transaction a clash at a later step goes back to a savepoint, and the transaction goes on" :=
  Sql.Tests.talk 3
    [
      Postgres.Tests.hears
        ["BEGIN ISOLATION LEVEL SERIALIZABLE", "SAVEPOINT body", "SAVEPOINT write", "insert into seats values ('ada')"]
        [
          Postgres.Tests.did "BEGIN",
          Postgres.Tests.did "SAVEPOINT",
          Postgres.Tests.did "SAVEPOINT",
          Postgres.Tests.did "INSERT 0 1",
          Postgres.Tests.ready InTransaction
        ],
      Postgres.Tests.hears Sql.Tests.secondStep [Postgres.Tests.gave [], Postgres.Tests.ready InTransaction],
      Postgres.Tests.hears ["ROLLBACK TO SAVEPOINT write", "RELEASE SAVEPOINT write", "select who from seats"] [
        Postgres.Tests.did "ROLLBACK",
        Postgres.Tests.did "RELEASE",
        Postgres.Tests.gave ["rival"],
        Postgres.Tests.ready InTransaction
      ],
      Sql.Tests.committed,
      Postgres.Tests.goodbye
    ]
    (() =>
      match Throw.toResult (() =>
        Sql.transaction
          ((() =>
            let saved := Sql.Tests.twoSteps.save
            "${Sql.Tests.how saved}, ${Sql.Tests.count "select who from seats"} taken"): ()
            → {Sql (), Fail, Throw Text} Text)) with
        | Ok said => said
        | Err why => why)
    == ("refused: Taken \"seats\", 1 taken", [])

--| A transaction inside a transaction; the inner one refuses.
def Sql.Tests.nested (): {Sql (), Fail, Throw Text} Text :=
  let first := Sql.Tests.count "select who from seats"
  let inner := Throw.toResult (() => Sql.transaction Sql.Tests.lastSeat)
  let _ := (Sql.Tests.writing ["insert into seats values ('ada')"]).save
  "${first}, ${inner}"

test "Sql.overPostgres: a transaction inside another joins it as a savepoint, and its refusal takes back only its own writes" :=
  Sql.Tests.talk 3
    [
      Postgres.Tests.hears Postgres.Tests.begin (Postgres.Tests.begun ["rival"]),
      Postgres.Tests.hears ["SAVEPOINT nested", "select who from seats"] [
        Postgres.Tests.did "SAVEPOINT",
        Postgres.Tests.gave ["rival"],
        Postgres.Tests.ready InTransaction
      ],
      Postgres.Tests.hears
        ["ROLLBACK TO SAVEPOINT nested", "RELEASE SAVEPOINT nested", "insert into seats values ('ada')"]
        [
          Postgres.Tests.did "ROLLBACK",
          Postgres.Tests.did "RELEASE",
          Postgres.Tests.did "INSERT 0 1",
          Postgres.Tests.ready InTransaction
        ],
      Sql.Tests.committed,
      Postgres.Tests.goodbye
    ]
    (() =>
      match Throw.toResult (() => Sql.transaction Sql.Tests.nested) with
        | Ok said => said
        | Err why => why)
    == ("1, Err \"no seats left\"", [])

test "Sql.overPostgres: a server that can't be reached is a Fail, and the program's own Fail closes the connection" :=
  Entropy.predictable 0 (() =>
    Clock.fixed (Instant.ofSeconds 0) (() =>
      Net.expecting [] (() =>
        Fail.toResult (() =>
          Sql.overPostgres Postgres.Tests.desk
            { tables = [] }
            (tables := [])
            ((() => "ran"): () → {Sql (), Net, Clock, Fail} Text)))))
    |> .fst
    |> .isErr
    ∧ Sql.Tests.talk 3 [Postgres.Tests.goodbye] (() => Fail.fail "the program's own")
      == ("failed: the program's own", [])

-- A broken database fails the operation, and the program goes on (SW-8017)

test "Sql.overPostgres: a transaction the server refuses fails where it stands, and the next operation is answered" :=
  Sql.Tests.talk 3
    [
      Postgres.Tests.hears Postgres.Tests.begin (Postgres.Tests.begun []),
      Postgres.Tests.hears Postgres.Tests.insert [Postgres.Tests.erred "23514", Postgres.Tests.ready FailedTransaction],
      Sql.Tests.rolledBack,
      Sql.Tests.seats,
      Postgres.Tests.goodbye
    ]
    (() =>
      let first := Sql.Tests.trying Sql.Tests.booking
      "${first}; then ${Sql.Tests.count "select who from seats"} seats")
    == ("failed: the database failed inside a transaction, and nothing of it was saved: error 23514; then 2 seats", [])

test "Sql.overPostgres: a connection lost before COMMIT is sent is made again, and the transaction runs again on it" :=
  Sql.Tests.talks 3
    [
      [
        Postgres.Tests.hears Postgres.Tests.begin (Postgres.Tests.begun []),
        Postgres.Tests.on Postgres.Tests.insert [Net.Step.HangsUp]
      ],
      [
        Postgres.Tests.hears Postgres.Tests.begin (Postgres.Tests.begun []),
        Postgres.Tests.hears Postgres.Tests.insert Postgres.Tests.inserted,
        Sql.Tests.committed,
        Postgres.Tests.goodbye
      ]
    ]
    Sql.Tests.booking
    == ("saved: seat 1", [])

test "Sql.overPostgres: a lost COMMIT is never run again; the failure says nobody knows, and the next operation connects again" :=
  Sql.Tests.talks 3
    [
      [
        Postgres.Tests.hears Postgres.Tests.begin (Postgres.Tests.begun []),
        Postgres.Tests.hears Postgres.Tests.insert Postgres.Tests.inserted,
        Postgres.Tests.on ["COMMIT"] [Net.Step.HangsUp]
      ],
      [Sql.Tests.seats, Postgres.Tests.goodbye]
    ]
    (() =>
      let first := Sql.Tests.trying Sql.Tests.booking
      "${first}; then ${Sql.Tests.count "select who from seats"} seats")
    == (
      "failed: the connection was lost while committing, and nobody knows whether the transaction was saved: the server hung up; then 2 seats",
      []
    )

test "Sql.overPostgres: outside a transaction a read on a lost connection is sent again on a new one, and a write is not" :=
  Sql.Tests.talks 3
    [[Postgres.Tests.on ["select who from seats"] [Net.Step.HangsUp]], [Sql.Tests.seats, Postgres.Tests.goodbye]]
    (() => "${Sql.Tests.count "select who from seats"} seats")
    == ("2 seats", [])
    ∧ Sql.Tests.talks 3
      [[Postgres.Tests.on Postgres.Tests.insert [Net.Step.HangsUp]], [Sql.Tests.seats, Postgres.Tests.goodbye]]
      (() =>
        let first :=
          Sql.Tests.trying (() => Sql.Tests.how (Sql.Tests.writing ["insert into seats values ('ada')"]).save)
        "${first}; then ${Sql.Tests.count "select who from seats"} seats")
      == (
        "failed: the connection was lost under a write, and nobody knows whether it was saved: the server hung up; then 2 seats",
        []
      )

test "Sql.overPostgres: a connection the server closed while idle is found before anything is sent, and made again" :=
  Sql.Tests.talks 3
    [
      [{ hears = Bytes.empty, does = [Net.Step.HangsUp] }],
      [
        Postgres.Tests.hears Postgres.Tests.insert [Postgres.Tests.did "INSERT 0 1", Postgres.Tests.ready Idle],
        Postgres.Tests.hears Postgres.Tests.begin (Postgres.Tests.begun ["rival"]),
        Sql.Tests.declined,
        Postgres.Tests.goodbye
      ]
    ]
    (() =>
      let saved := Sql.Tests.how (Sql.Tests.writing ["insert into seats values ('ada')"]).save
      "${saved}; ${Sql.Tests.booking ()}")
    == ("saved; declined: no seats left", [])

test "Sql.overPostgres: with the database down each operation makes one attempt to connect and fails, and the program goes on" :=
  Sql.Tests.talks 3 [[Postgres.Tests.on ["select who from seats"] [Net.Step.HangsUp]]] (() =>
    let first := Sql.Tests.trying (() => "${Sql.Tests.count "select who from seats"} seats")
    let second := Sql.Tests.trying Sql.Tests.booking
    "${first}; ${second}")
    == (
      "failed: can't reach the database: can't connect: Refused; failed: can't reach the database: can't connect: Refused",
      []
    )

-- ── A key the database makes ─────────────────────────────────────────────

def Sql.Tests.step (text: Text): Sql.Step := { statement = Sql.Tests.plain text }

--| An add by hand: a note in the log first, the insert that returns its
--| number, then a status that uses the number. A number over 99 is one
--| the status can't hold.
def Sql.Tests.adding: Sql.Add () := {
  refused = None,
  before = [Sql.Tests.step "insert into log values ('adding')"],
  steps = [
    { statement = Sql.Tests.plain "insert into parcels default values returning id", noRow = Some (Taken "parcels") }
  ],
  read = match
    | [{ text = Some number, .. }] if number.toNat.isSome => Ok (number.toNat.getOr 0)
    | _ => Err Sql.Tests.unread,
  rest = key => [Sql.Tests.step "insert into statuses values (${key})"],
  fresh = state key => True,
  apply = key state => Ok state,
  does = key state => state,
  saves = key => Sql.Tests.kept,
  above = state => 0,
  aboveFresh = state gap => byComputing,
  unfit = key => if 99 < key then Some (CantHold "statuses" "parcel" Sql.Unheld.OutsideBigint) else None
}

def Sql.Tests.unread: Sql.Unread := { table = "parcels", column = "id", wrong = Unreadable }

--| How an add ended, in a line.
def Sql.Tests.made: (saved: Result Nat Sql.Clash) → Text
  | Ok key => "made ${key}"
  | Err clash => "refused: ${clash}"

def Sql.Tests.addBegun: Net.Exchange :=
  Postgres.Tests.hears ["BEGIN ISOLATION LEVEL SERIALIZABLE", "SAVEPOINT body", "insert into log values ('adding')"] [
    Postgres.Tests.did "BEGIN",
    Postgres.Tests.did "SAVEPOINT",
    Postgres.Tests.did "INSERT 0 1",
    Postgres.Tests.ready InTransaction
  ]

def Sql.Tests.addInsert (rows: List Text): Net.Exchange :=
  Postgres.Tests.hears ["insert into parcels default values returning id"] [
    Postgres.Tests.gave rows,
    Postgres.Tests.ready InTransaction
  ]

test "Sql.overPostgres: an add sends what goes before it first, then the insert, then what uses the number, in one transaction" :=
  Sql.Tests.talk 3
    [
      Sql.Tests.addBegun,
      Sql.Tests.addInsert ["7"],
      Postgres.Tests.hears ["insert into statuses values (7)"] Postgres.Tests.inserted,
      Sql.Tests.committed,
      Postgres.Tests.goodbye
    ]
    (() => Sql.Tests.made Sql.Tests.adding.save)
    == ("made 7", [])

test "Sql.overPostgres: an add whose insert returns no row is refused, and what went before it is taken back" :=
  Sql.Tests.talk 3 [Sql.Tests.addBegun, Sql.Tests.addInsert [], Sql.Tests.declined, Postgres.Tests.goodbye] (() =>
    Sql.Tests.made Sql.Tests.adding.save)
    == ("refused: Taken \"parcels\"", [])

test "Sql.overPostgres: a number the rest can't hold is refused once it is read, the rest is not sent, and the insert is taken back" :=
  Sql.Tests.talk 3 [Sql.Tests.addBegun, Sql.Tests.addInsert ["100"], Sql.Tests.declined, Postgres.Tests.goodbye] (() =>
    Sql.Tests.made Sql.Tests.adding.save)
    == ("refused: CantHold \"statuses\" \"parcel\": a number outside `bigint`, which goes from -2^63 to 2^63 - 1", [])

test "Sql.overPostgres: an add refused before sending sends nothing" :=
  Sql.Tests.talk 3 [Postgres.Tests.goodbye] (() =>
    Sql.Tests.made { Sql.Tests.adding | refused = Some (NotMade "parcels") }.save)
    == ("refused: NotMade \"parcels\"", [])

test "Sql.overPostgres: inside a transaction an add is under a savepoint, and a refused one leaves the transaction going" :=
  Sql.Tests.talk 3
    [
      Postgres.Tests.hears
        ["BEGIN ISOLATION LEVEL SERIALIZABLE", "SAVEPOINT body", "SAVEPOINT write", "insert into log values ('adding')"]
        [
          Postgres.Tests.did "BEGIN",
          Postgres.Tests.did "SAVEPOINT",
          Postgres.Tests.did "SAVEPOINT",
          Postgres.Tests.did "INSERT 0 1",
          Postgres.Tests.ready InTransaction
        ],
      Sql.Tests.addInsert [],
      Postgres.Tests.hears
        ["ROLLBACK TO SAVEPOINT write", "RELEASE SAVEPOINT write", "SAVEPOINT write",
          "insert into log values ('adding')"]
        [
          Postgres.Tests.did "ROLLBACK",
          Postgres.Tests.did "RELEASE",
          Postgres.Tests.did "SAVEPOINT",
          Postgres.Tests.did "INSERT 0 1",
          Postgres.Tests.ready InTransaction
        ],
      Sql.Tests.addInsert ["8"],
      Postgres.Tests.hears ["insert into statuses values (8)"] Postgres.Tests.inserted,
      Postgres.Tests.hears ["RELEASE SAVEPOINT write", "COMMIT"] [
        Postgres.Tests.did "RELEASE",
        Postgres.Tests.did "COMMIT",
        Postgres.Tests.ready Idle
      ],
      Postgres.Tests.goodbye
    ]
    (() =>
      match Throw.toResult (() =>
        Sql.transaction
          ((() =>
            let first := Sql.Tests.adding.save
            let second := Sql.Tests.adding.save
            "${Sql.Tests.made first}, then ${Sql.Tests.made second}"): () → {Sql (), Fail, Throw Text} Text)) with
        | Ok said => said
        | Err why => why)
    == ("refused: Taken \"parcels\", then made 8", [])

-- ── The check of every connection ────────────────────────────────────────

--| A schema made from one migration, which the scripted database has
--| not run: the one stop of its report.
def Sql.Tests.ahead: Sql.Schema := { tables = [], migrations = [{ number = 1, file = "001-seats.sql", hash = "" }] }

def Sql.Tests.behind: Text :=
  "the database is behind this program: 001-seats.sql has not been run on it (run the migrations, then start again)"

--| How the handler starts on a server that answers its check as
--| [`Sql.Tests.checked`] does, with this schema and these accepted
--| stops: the notes the program was given, what it gave or how the handler
--| failed, and where the script was left.
def Sql.Tests.starting (schema: Sql.Schema) (accepted: List Text) (script: List Net.Exchange):
    ((List Text, Text), List Net.Unexpected) :=
  Entropy.predictable 0 (() =>
    Clock.fixed (Instant.ofSeconds 0) (() =>
      Net.expecting [[Postgres.Tests.hello, ..script]] (() =>
        State.run ([]: List Text) (() =>
          match Fail.toResult (() =>
            Sql.overPostgres Postgres.Tests.desk schema
              (accepted := accepted)
              (tables := [])
              [db := ()]
              (notes := State.put)
              (() => "started")) with
            | Ok said => said
            | Err why => "failed: ${why}"))))

test "Sql.overPostgres: a database behind the schema's migrations stops the handler at the start, and the connection is closed" :=
  Sql.Tests.starting Sql.Tests.ahead [] (Sql.Tests.checked ++ [Postgres.Tests.goodbye])
    == (
      (
        [],
        "failed: the database is not what the schema says:\nstop: ${Sql.Tests.behind}\nto start all the same, and take on yourself what each stop says, give `Sql.overPostgres` this:\n  (accepted := [\"${Sql.Tests.behind}\"])"
      ),
      []
    )

test "Sql.overPostgres: an accepted stop lets the handler start, and reaches the program as a note" :=
  Sql.Tests.starting Sql.Tests.ahead [Sql.Tests.behind] (Sql.Tests.connected ++ [Postgres.Tests.goodbye])
    == ((["accepted: ${Sql.Tests.behind}"], "started"), [])

test "Sql.overPostgres: a new connection to a database that has moved ahead goes on, and tells only the notes that are new" :=
  let extra: Text → List Net.Exchange := name =>
    [
      Sql.Tests.set "serializable" "UTC" "ISO, MDY",
      Postgres.Tests.hears
        (Sql.Migrate.catalogueQueries ++ Sql.Verify.queries)
        ([Sql.Verify.Tests.answer [["toys", "r"], if name != "" => [name, "r"]]]
          ++ ((Sql.Migrate.catalogueQueries ++ Sql.Verify.queries).drop 1).map (_ => Postgres.Tests.gave [])
          ++ [Postgres.Tests.ready Idle]),
      Sql.Tests.limits "5s" "f"
    ]
  Entropy.predictable 0 (() =>
    Clock.fixed (Instant.ofSeconds 0) (() =>
      Net.expecting
        [
          [Postgres.Tests.hello, ..extra ""] ++ [Postgres.Tests.on ["select who from seats"] [Net.Step.HangsUp]],
          [Postgres.Tests.hello, ..extra "boxes"] ++ [Sql.Tests.seats, Postgres.Tests.goodbye]
        ]
        (() =>
          State.run ([]: List Text) (() =>
            match Fail.toResult (() =>
              Sql.overPostgres Postgres.Tests.desk
                { tables = [] }
                (tables := [])
                [db := ()]
                (notes := lines => State.modify (said => said ++ ["told:", ..lines]))
                (() => "${Sql.Tests.count "select who from seats"} seats")) with
              | Ok said => said
              | Err why => "failed: ${why}"))))
    == (
      (
        ["told:", "toys is in the database and not in the schema: the library never touches it",
          "the schema names no migrations: whether all have run was not checked", "told:",
          "boxes is in the database and not in the schema: the library never touches it"],
        "2 seats"
      ),
      []
    )

--| How the handler starts with [`Sql.Tests.shelfSchema`], when the program
--| gives these tables: the notes, what it gave or how it failed, and
--| where the scripts were left.
def Sql.Tests.comparing (accepted: List Text) (tables: List Sql.Described) (script: List (List Net.Exchange)):
    ((List Text, Text), List Net.Unexpected) :=
  Entropy.predictable 0 (() =>
    Clock.fixed (Instant.ofSeconds 0) (() =>
      Net.expecting script (() =>
        State.run ([]: List Text) (() =>
          match Fail.toResult (() =>
            Sql.overPostgres Postgres.Tests.desk Sql.Tests.shelfSchema
              (accepted := accepted)
              (tables := tables)
              [db := ()]
              (notes := State.put)
              (() => "started")) with
            | Ok said => said
            | Err why => "failed: ${why}"))))

--| The shelf's tables as a later migration left them: a loan has a day it
--| is due, which the program's [`Sql.Tests.loans`] doesn't know.
def Sql.Tests.shelfSchema: Sql.Schema := {
  tables = [
    {
      name = "books",
      columns = [{ name = "id", kind = IntegerKind, nullable = False }],
      key = ["id"],
      unique = [],
      references = []
    },
    {
      name = "loans",
      columns = [
        { name = "id", kind = IntegerKind, nullable = False },
        { name = "book", kind = IntegerKind, nullable = False },
        { name = "due", kind = IntegerKind, nullable = True }
      ],
      key = ["id"],
      unique = [],
      references = [{ column = "book", target = "books", key = "id" }]
    }
  ]
}

def Sql.Tests.dueUnread: Text := "the schema's column loans.due is not among the table's columns"

test "Sql.overPostgres: a table behind the schema stops the handler before it connects" :=
  let ((notes, said), left) := Sql.Tests.comparing [] [Sql.Tests.books.described, Sql.Tests.loans.described] []
  said.startsWith "failed: the program's tables are not what the schema says:\nstop: ${Sql.Tests.dueUnread}\n"
    ∧ said.endsWith "\n  (accepted := [\"${Sql.Tests.dueUnread}\"])"
    ∧ (notes, left) == ([], [])

test "Sql.Schema.compared: tables that fit say nothing, one not given is a note, and so is giving none" :=
  Sql.Tests.shelfSchema.compared [Sql.Tests.books.described]
    == {
      stops = [],
      notes = ["the schema's table loans is not among the tables given to `Sql.overPostgres`, so nothing compared it with the program's: a renamed column of it is only found by the first request that uses it"]
    }
    ∧ (Sql.Tests.shelfSchema.compared []).stops.isEmpty
    ∧ (Sql.Tests.shelfSchema.compared []).notes.length == 1
    ∧ ({ tables = [] }: Sql.Schema).compared [] == { stops = [], notes = [] }
    ∧ (Sql.Tests.shelfSchema.compared [Sql.Tests.books.described, Sql.Tests.loans.described]).stops.map Sql.Verify.named
      == [Sql.Tests.dueUnread]

test "Sql.overPostgres: a column left over to older versions is no difference of the tables, and may be gone from the database" :=
  let absent := (name: Text) => "the table ${name} is in the schema and not in the database"
  let loans := Sql.Tests.loans.described |> .withLeftOver "due" (Option Nat)
  let ((notes, said), left) := Sql.Tests.comparing [absent "books", absent "loans"] [Sql.Tests.books.described, loans] [
    [Postgres.Tests.hello, ..Sql.Tests.connected] ++ [Postgres.Tests.goodbye]
  ]
  (notes.take 1, said, left) == (["accepted: ${absent "books"}"], "started", [])
    ∧ ((Sql.Tests.shelfSchema.asUsedBy [loans]).tables.flatMap .columns |> .map .name) == ["id", "id", "book"]

test "Sql.overPostgres: a table's difference can be accepted, and is the first note" :=
  let absent := (name: Text) => "the table ${name} is in the schema and not in the database"
  let ((notes, said), left) :=
    Sql.Tests.comparing
      [Sql.Tests.dueUnread, absent "books", absent "loans"]
      [Sql.Tests.books.described, Sql.Tests.loans.described]
      [[Postgres.Tests.hello, ..Sql.Tests.connected] ++ [Postgres.Tests.goodbye]]
  (notes.take 2, said, left) == (["accepted: ${Sql.Tests.dueUnread}", "accepted: ${absent "books"}"], "started", [])

type Sql.Tests.Sort = | Cat | Dog

def Sql.Tests.Sort.spelling: Spelling Sql.Tests.Sort :=
  Spelling.of (match
    | Sql.Tests.Sort.Cat => "cat"
    | Sql.Tests.Sort.Dog => "dog")

instance Sql.Tests.Sort.plain: Sql.Plain Sql.Tests.Sort := Sql.Tests.Sort.spelling.plain

instance Sql.Tests.Sort.stored: Sql.Stored Sql.Tests.Sort := Sql.Tests.Sort.spelling.stored

@[sql]
type Sql.Tests.Pet = { id: Nat, name: Sql.Tests.Sort }

type Sql.Tests.Home = { pets: List Sql.Tests.Pet }

def Sql.Tests.pets: Sql.Table Sql.Tests.Home Sql.Tests.Pet := Sql.table .pets (key := .id)

test "Sql.overPostgres: a check that lists the words of a column's type is in no note at the start, and any other is" :=
  let sorts := "CHECK ((name = ANY (ARRAY['cat'::text, 'dog'::text])))"
  let counted := "CHECK ((id > 0))"
  let schema: Sql.Schema := {
    tables = [
      {
        name = "pets",
        columns = [
          { name = "id", kind = IntegerKind, nullable = False },
          { name = "name", kind = TextKind, nullable = False }
        ],
        key = ["id"],
        unique = [],
        references = [],
        checks = [sorts, counted]
      }
    ]
  }
  let looked := [
    [["pets", "r"]],
    [["pets", "id", "20", "bigint", "true"], ["pets", "name", "25", "text", "true"]],
    [
      ["pets", "pets_pkey", "p", "id", "", "", " ", " ", "false", "PRIMARY KEY (id)"],
      ["pets", "pets_name_check", "c", "name", "", "", " ", " ", "false", sorts],
      ["pets", "pets_id_check", "c", "id", "", "", " ", " ", "false", counted]
    ],
    ..(Sql.Verify.Tests.asMade "false").drop 3
  ]
  let script := [
    Postgres.Tests.hello,
    Sql.Tests.set "serializable" "UTC" "ISO, MDY",
    Sql.Verify.Tests.write Sql.Verify.Tests.asked looked,
    Sql.Tests.limits "5s" "f",
    Postgres.Tests.goodbye
  ]
  Entropy.predictable 0 (() =>
    Clock.fixed (Instant.ofSeconds 0) (() =>
      Net.expecting [script] (() =>
        State.run ([]: List Text) (() =>
          match Fail.toResult (() =>
            Sql.overPostgres Postgres.Tests.desk schema
              (tables := [Sql.Tests.pets.described])
              [db := ()]
              (notes := State.put)
              (() => "started")) with
            | Ok said => said
            | Err why => "failed: ${why}"))))
    == (
      (
        [
          "no table of the program's declares these checks with `.withCheck`, so a write that breaks one fails (a 500) and saves nothing: pets ${counted}",
          "the schema names no migrations: whether all have run was not checked"
        ],
        "started"
      ),
      []
    )

test "Sql.overPostgres: a connection that is not serializable is refused and closed" :=
  Sql.Tests.starting { tables = [] } [] [Sql.Tests.set "read committed" "UTC" "ISO, MDY", Postgres.Tests.goodbye]
    == (
      (
        [],
        "failed: the connection is not serializable, though it was asked to be: the database, or a pooler in front of it, sets transaction_isolation itself"
      ),
      []
    )

test "Sql.overPostgres: a connection whose times are not in UTC and ISO's form is refused and closed" :=
  [("Europe/Paris", "ISO, MDY"), ("UTC", "SQL, DMY")].map ((zone, style) =>
    Sql.Tests.starting { tables = [] } [] [Sql.Tests.set "serializable" zone style, Postgres.Tests.goodbye])
    == [
      (
        (
          [],
          "failed: the connection's TimeZone is Europe/Paris, though it was asked to be UTC, the only one the library reads dates and times in: the database, or a pooler in front of it, sets TimeZone itself"
        ),
        []
      ),
      (
        (
          [],
          "failed: the connection's DateStyle is SQL, DMY, though it was asked to be ISO, the only one the library reads dates and times in: the database, or a pooler in front of it, sets DateStyle itself"
        ),
        []
      )
    ]

test "Sql.overPostgres: no tries is read as one" :=
  Sql.Tests.talk 0
    [
      Postgres.Tests.hears Postgres.Tests.begin (Postgres.Tests.begun []),
      Postgres.Tests.hears Postgres.Tests.insert Postgres.Tests.inserted,
      Sql.Tests.committed,
      Postgres.Tests.goodbye
    ]
    Sql.Tests.booking
    == ("saved: seat 1", [])

test "Sql.overPostgres: a notes function that fails stops the handler with its reason, and the connection is closed" :=
  Entropy.predictable 0 (() =>
    Clock.fixed (Instant.ofSeconds 0) (() =>
      Net.expecting [[Postgres.Tests.hello, ..Sql.Tests.connected] ++ [Postgres.Tests.goodbye]] (() =>
        Fail.toResult (() =>
          Sql.overPostgres Postgres.Tests.desk
            { tables = [] }
            (tables := [])
            [db := ()]
            (notes := lines => Fail.fail "no log to write to")
            (() => "started")))))
    == (Err "no log to write to", [])

-- ── Refusals the model answers: a row pointed at that isn't there, or still pointed at ──

--| Books by number, and loans of them: a loan is its number and its
--| book's. The library's own writes, so that what is sent is what a
--| program's writes send.
type Sql.Tests.Shelf = {
  books: List Sql.Tests.Book,
  loans: List Sql.Tests.Loan
}

@[sql]
type Sql.Tests.Book = { id: Nat }

@[sql]
type Sql.Tests.Loan = { id: Nat, book: Nat }

def Sql.Tests.loanOf: Sql.Link Sql.Tests.Shelf Sql.Tests.Loan Sql.Tests.Book :=
  Sql.link .loans .book (to := .books) (key := .id)

def Sql.Tests.books: Sql.Table Sql.Tests.Shelf Sql.Tests.Book :=
  Sql.table .books (key := .id) |> .referredToBy Sql.Tests.loanOf

def Sql.Tests.loans: Sql.Table Sql.Tests.Shelf Sql.Tests.Loan :=
  Sql.table .loans (key := .id) |> .refersBy Sql.Tests.loanOf

--| The server hears `before` and then these steps' statements, with
--| their values, in one write, and says `says`.
def Sql.Tests.asked (before: List Text) (steps: List Sql.Step) (says: List Bytes): Net.Exchange := {
  hears = (Postgres.Exchange.write
        (before.map (text => (text, []))
          ++ steps.map (step => (step.statement.query.text, step.statement.query.values)))).getOr Bytes.empty,
  does = [Net.Step.Says (Bytes.concat says)]
}

--| [`Sql.Tests.talk`] for a program on the shelf.
def Sql.Tests.lending (script: List Net.Exchange) (prog: () → {Sql Sql.Tests.Shelf, Net, Clock, Fail} Text):
    (Text, List Net.Unexpected) :=
  Entropy.predictable 0 (() =>
    Clock.fixed (Instant.ofSeconds 0) (() =>
      Net.expecting [[Postgres.Tests.hello, ..Sql.Tests.connected] ++ script] (() =>
        match Fail.toResult (() => Sql.overPostgres Postgres.Tests.desk { tables = [] } (tables := []) prog) with
          | Ok said => said
          | Err why => "failed: ${why}")))

def Sql.Tests.opened: List Text := ["BEGIN ISOLATION LEVEL SERIALIZABLE", "SAVEPOINT body"]

def Sql.Tests.openedSaid: List Bytes := [Postgres.Tests.did "BEGIN", Postgres.Tests.did "SAVEPOINT"]

--| A loan of book 9, which the shelf of these tests hasn't.
def Sql.Tests.stray: Sql.Write Sql.Tests.Shelf := Sql.Tests.loans.insert { id = 77, book = 9 }

test "Sql: a loan's insert asks first whether the number is taken, then whether the book is there" :=
  Sql.Tests.stray.steps.map (step => (step.statement.text, step.noRow, step.atRows))
    == [
      ("select 1 from \"loans\" where \"id\" = $1 limit $2", None, Some (1, Taken "loans")),
      ("select 1 from \"books\" where \"id\" = $1", Some (Missing "loans" "book" "books"), None),
      (
        "insert into \"loans\" (\"id\", \"book\") values ($1, $2) on conflict do nothing returning \"id\"",
        Some (Taken "loans"),
        None
      )
    ]

test "Sql: a delete of books asks first whether a loan points at one of them" :=
  (Sql.Tests.books.deleteThat ((Sql.is 9).on (.id))).steps.map (step => (step.statement.text, step.atRows))
    == [
      (
        "select 1 from \"loans\" where \"book\" in (select \"id\" from \"books\" where (\"id\" = $1)) limit $2",
        Some (1, StillUsed "books" "loans" "book")
      ),
      ("delete from \"books\" where \"id\" = $1", None)
    ]

test "Sql.overPostgres: a row that points at nothing is Missing, as on the model: asked, never the server's error" :=
  let steps := Sql.Tests.stray.steps
  Sql.Tests.lending
    [
      Sql.Tests.asked Sql.Tests.opened
        (steps.take 1)
        (Sql.Tests.openedSaid ++ [Postgres.Tests.gave [], Postgres.Tests.ready InTransaction]),
      Sql.Tests.asked [] (steps.drop 1 |> .take 1) [Postgres.Tests.gave [], Postgres.Tests.ready InTransaction],
      Sql.Tests.declined,
      Postgres.Tests.goodbye
    ]
    (() => Sql.Tests.how Sql.Tests.stray.save)
    == ("refused: Missing \"loans\" \"book\" \"books\"", [])
    ∧ (Sql.onModel ({ books = [{ id = 1 }], loans = [] }: Sql.Tests.Shelf) Kept (() =>
      Fail.toResult (() => Sql.Tests.stray.save))).snd
      == Ok (Err (Missing "loans" "book" "books"))

test "Sql.overPostgres: a row taken and pointing at nothing is Taken on both, the first asked" :=
  Sql.Tests.lending
    [
      Sql.Tests.asked Sql.Tests.opened
        (Sql.Tests.stray.steps.take 1)
        (Sql.Tests.openedSaid ++ [Postgres.Tests.gave ["1"], Postgres.Tests.ready InTransaction]),
      Sql.Tests.declined,
      Postgres.Tests.goodbye
    ]
    (() => Sql.Tests.how Sql.Tests.stray.save)
    == ("refused: Taken \"loans\"", [])
    ∧ (Sql.onModel ({ books = [{ id = 1 }], loans = [{ id = 77, book = 1 }] }: Sql.Tests.Shelf) Kept (() =>
      Fail.toResult (() => Sql.Tests.stray.save))).snd
      == Ok (Err (Taken "loans"))

test "Sql.overPostgres: a row still pointed at is StillUsed, as on the model, and the delete is not sent" :=
  let gone := Sql.Tests.books.deleteThat ((Sql.is 1).on (.id))
  Sql.Tests.lending
    [
      Sql.Tests.asked Sql.Tests.opened
        (gone.steps.take 1)
        (Sql.Tests.openedSaid ++ [Postgres.Tests.gave ["1"], Postgres.Tests.ready InTransaction]),
      Sql.Tests.declined,
      Postgres.Tests.goodbye
    ]
    (() => Sql.Tests.how gone.save)
    == ("refused: StillUsed \"books\" \"loans\" \"book\"", [])
    ∧ (Sql.onModel ({ books = [{ id = 1 }], loans = [{ id = 77, book = 1 }] }: Sql.Tests.Shelf) Kept (() =>
      Fail.toResult (() => gone.save))).snd
      == Ok (Err (StillUsed "books" "loans" "book"))

test "Sql.overPostgres: inside a transaction a Missing takes back to the write's savepoint, and the transaction goes on" :=
  let steps := Sql.Tests.stray.steps
  Sql.Tests.lending
    [
      Sql.Tests.asked
        (Sql.Tests.opened ++ ["SAVEPOINT write"])
        (steps.take 1)
        (Sql.Tests.openedSaid
          ++ [Postgres.Tests.did "SAVEPOINT", Postgres.Tests.gave [], Postgres.Tests.ready InTransaction]),
      Sql.Tests.asked [] (steps.drop 1 |> .take 1) [Postgres.Tests.gave [], Postgres.Tests.ready InTransaction],
      Sql.Tests.asked
        ["ROLLBACK TO SAVEPOINT write", "RELEASE SAVEPOINT write"]
        (Sql.Tests.books.insert { id = 9 }).steps
        [
          Postgres.Tests.did "ROLLBACK",
          Postgres.Tests.did "RELEASE",
          Postgres.Tests.gave ["9"],
          Postgres.Tests.ready InTransaction
        ],
      Sql.Tests.committed,
      Postgres.Tests.goodbye
    ]
    (() =>
      match Throw.toResult (() =>
        Sql.transaction
          ((() =>
            let loan := Sql.Tests.stray.save
            let book := (Sql.Tests.books.insert { id = 9 }).save
            "${Sql.Tests.how loan}, then ${Sql.Tests.how book}"): ()
            → {Sql Sql.Tests.Shelf, Fail, Throw Text} Text)) with
        | Ok said => said
        | Err why => why)
    == ("refused: Missing \"loans\" \"book\" \"books\", then saved", [])

--| Loan 77 given back, which must be there.
def Sql.Tests.givenBack: Sql.Write Sql.Tests.Shelf := Sql.Tests.loans.deleteExisting (.id) (Sql.is 77)

test "Sql.overPostgres: a delete that must find a row is one statement, refused by the server's count of none" :=
  Sql.Tests.lending
    [
      Sql.Tests.asked [] Sql.Tests.givenBack.steps [Postgres.Tests.did "DELETE 1", Postgres.Tests.ready Idle],
      Sql.Tests.asked [] Sql.Tests.givenBack.steps [Postgres.Tests.did "DELETE 0", Postgres.Tests.ready Idle],
      Postgres.Tests.goodbye
    ]
    (() => "${Sql.Tests.how Sql.Tests.givenBack.save}, then ${Sql.Tests.how Sql.Tests.givenBack.save}")
    == ("saved, then refused: NoSuchRow \"loans\"", [])
    ∧ (Sql.Tests.givenBack.steps.map .statement.text) == ["delete from \"loans\" where \"id\" = $1"]

test "Sql.overPostgres: a plain delete of no row is saved, as on the model" :=
  let gone := Sql.Tests.loans.delete (.id) (Sql.is 77)
  Sql.Tests.lending
    [Sql.Tests.asked [] gone.steps [Postgres.Tests.did "DELETE 0", Postgres.Tests.ready Idle], Postgres.Tests.goodbye]
    (() => Sql.Tests.how gone.save)
    == ("saved", [])

--| Book 1 numbered 9: two questions whether 9 is taken, one whether a
--| loan points at book 1, and the update.
def Sql.Tests.renumbered: Sql.Write Sql.Tests.Shelf := Sql.Tests.books.set [Sql.to (.id) 9] (.id) (Sql.is 1)

--| One run of it alone, whose questions find nothing and whose update is
--| refused for a row the transaction can't see.
def Sql.Tests.renumberedUnseen: List Net.Exchange :=
  let steps := Sql.Tests.renumbered.steps
  let nothing := [Postgres.Tests.gave [], Postgres.Tests.ready InTransaction]
  [
    Sql.Tests.asked Sql.Tests.opened (steps.take 1) (Sql.Tests.openedSaid ++ nothing),
    Sql.Tests.asked [] (steps.drop 1 |> .take 1) nothing,
    Sql.Tests.asked [] (steps.drop 2 |> .take 1) nothing,
    Sql.Tests.asked [] (steps.drop 3) [Postgres.Tests.erred "23505", Postgres.Tests.ready FailedTransaction],
    Sql.Tests.rolledBack
  ]

test "Sql.overPostgres: an update of a key refused for a row it couldn't see goes again, and is Taken" :=
  Sql.Tests.lending
    (Sql.Tests.renumberedUnseen
      ++ [
        Sql.Tests.asked Sql.Tests.opened
          (Sql.Tests.renumbered.steps.take 1)
          (Sql.Tests.openedSaid ++ [Postgres.Tests.gave ["1"], Postgres.Tests.ready InTransaction]),
        Sql.Tests.asked [] (Sql.Tests.renumbered.steps.drop 1 |> .take 1) [
          Postgres.Tests.gave ["1"],
          Postgres.Tests.ready InTransaction
        ],
        Sql.Tests.declined,
        Postgres.Tests.goodbye
      ])
    (() => Sql.Tests.how Sql.Tests.renumbered.save)
    == ("refused: Taken \"books\"", [])

test "Sql.Live.verdict: a unique constraint's refusal is a conflict only where the row is known to be unseen" :=
  let refused := (code: Text) =>
    match Postgres.Error.ofFields [(67, code), (77, "clash"), (116, "books")] with
      | Some error => StatementRefused error
      | None => Closed
  let books := (unique: List (List Text)) =>
    ({ tables = [{ name = "books", columns = [], key = ["id"], unique, references = [] }] }: Sql.Schema)
  let verdict := (schema: Sql.Schema) (code: Text) (asked: Bool) =>
    match Sql.Live.verdict schema (refused code) asked with
      | Conflict => "conflict"
      | Clash => "clash"
      | Stays => "stays"
  Sql.Live.asksTaken Sql.Tests.renumbered.steps
    ∧ !(Sql.Live.asksTaken Sql.Tests.givenBack.steps)
    ∧ verdict (books [["title"]]) "23505" True == "conflict"
    ∧ verdict (books [["title"]]) "23505" False == "clash"
    ∧ verdict (books [["title"], ["shelf", "place"]]) "23505" True == "conflict"
    ∧ verdict { tables = [] } "23505" True == "clash"
    -- An exclusion constraint is not asked about.
    ∧ verdict (books [["title"]]) "23P01" True == "clash"
    ∧ verdict { tables = [] } "40001" False == "conflict"
    ∧ verdict (books []) "23503" True == "stays"

test "Sql.overPostgres: a connection lost on the last try is told as that, not as tries that ran out" :=
  Sql.Tests.talk 1
    [
      Postgres.Tests.hears Postgres.Tests.begin (Postgres.Tests.begun []),
      Postgres.Tests.on Postgres.Tests.insert [Net.Step.HangsUp]
    ]
    (() => Sql.Tests.trying Sql.Tests.booking)
    == (
      "failed: the database failed inside a transaction, and nothing of it was saved: the connection was lost: the server hung up",
      []
    )

test "Sql.overPostgres: when a later step must find a row and doesn't, the steps before it are taken back" :=
  let both := (Sql.Tests.books.insert { id = 9 }).then Sql.Tests.givenBack
  Sql.Tests.lending
    [
      Sql.Tests.asked Sql.Tests.opened
        (both.steps.take 1)
        (Sql.Tests.openedSaid ++ [Postgres.Tests.gave ["9"], Postgres.Tests.ready InTransaction]),
      Sql.Tests.asked [] (both.steps.drop 1) [Postgres.Tests.did "DELETE 0", Postgres.Tests.ready InTransaction],
      Sql.Tests.declined,
      Postgres.Tests.goodbye
    ]
    (() => Sql.Tests.how both.save)
    == ("refused: NoSuchRow \"loans\"", [])
    ∧ both.leaves { books = [], loans = [] } == { books = [], loans = [] }

-- ── An insert that gave no row: taken, or refused by a rule nobody declared ──

--| Book 9 added, with nothing else to ask before it: one statement.
def Sql.Tests.ninth: Sql.Write Sql.Tests.Shelf := Sql.Tests.books.insert { id = 9 }

--| The question asked when the ninth book's insert gave no row.
def Sql.Tests.ninthShares: List Sql.Step :=
  Sql.Tests.ninth.steps.filterMap .unsure |> .map (sharing => { statement = sharing.statement })

--| The ninth book sent again with its question in one transaction, which
--| the server answers with these rows.
def Sql.Tests.ninthAgain (added shares: List Text): List Net.Exchange := [
  Sql.Tests.asked Sql.Tests.opened Sql.Tests.ninth.steps
    (Sql.Tests.openedSaid ++ [Postgres.Tests.gave added, Postgres.Tests.ready InTransaction]),
  if added.isEmpty => Sql.Tests.asked [] Sql.Tests.ninthShares [
    Postgres.Tests.gave shares,
    Postgres.Tests.ready InTransaction
  ]
]

--| The ninth book sent alone, and no row for it or for its question.
def Sql.Tests.ninthUnsure: List Net.Exchange := [
  Sql.Tests.asked [] Sql.Tests.ninth.steps [Postgres.Tests.gave [], Postgres.Tests.ready Idle],
  Sql.Tests.asked [] Sql.Tests.ninthShares [Postgres.Tests.gave [], Postgres.Tests.ready Idle]
]

test "Sql.overPostgres: an insert that gave no row is Taken when a row shares its key" :=
  Sql.Tests.lending
    [
      Sql.Tests.asked [] Sql.Tests.ninth.steps [Postgres.Tests.gave [], Postgres.Tests.ready Idle],
      Sql.Tests.asked [] Sql.Tests.ninthShares [Postgres.Tests.gave ["1"], Postgres.Tests.ready Idle],
      Postgres.Tests.goodbye
    ]
    (() => Sql.Tests.how Sql.Tests.ninth.save)
    == ("refused: Taken \"books\"", [])
    ∧ Sql.Tests.ninthShares.map .statement.text == ["select 1 from \"books\" where (\"id\" = $1) limit $2"]

test "Sql.overPostgres: an insert that gave no row fails when no row shares its key, naming the table's constraints" :=
  let ((said, left), rules) := (
    Sql.Tests.lending
      (Sql.Tests.ninthUnsure
        ++ Sql.Tests.ninthAgain [] []
        ++ [
          Sql.Tests.asked []
            (Sql.Tests.ninth.steps.filterMap .unsure
              |> .map (sharing =>
                { statement = { text = sharing.rules.text, values = [Sql.Value.Words "\"books\""] } }))
            [Postgres.Tests.gave ["books_pkey, odd_ones"], Postgres.Tests.ready InTransaction],
          Sql.Tests.rolledBack,
          Postgres.Tests.goodbye
        ])
      (() => Sql.Tests.how Sql.Tests.ninth.save),
    "the unique and exclusion constraints on it are books_pkey, odd_ones"
  )
  left == []
    ∧ said.startsWith
        "failed: the database failed inside a transaction, and nothing of it was saved: a new row of books was refused by a rule of the database's that the program doesn't declare"
    ∧ said.contains rules

test "Sql.overPostgres: a row in the way that goes before it is asked about is no hidden rule: the insert goes again" :=
  Sql.Tests.lending
    (Sql.Tests.ninthUnsure
      ++ Sql.Tests.ninthAgain ["9"] []
      ++ [
        Postgres.Tests.hears ["COMMIT"] [Postgres.Tests.did "COMMIT", Postgres.Tests.ready Idle],
        Postgres.Tests.goodbye
      ])
    (() => Sql.Tests.how Sql.Tests.ninth.save)
    == ("saved", [])

test "Sql: an add asks about the number its sequence gave, and about the other unique columns" :=
  (Sql.Example.numbered.add (a => { a, b = Some 5 })).steps.filterMap .unsure |> .map .statement.text
    == ["select 1 from \"pairs\" where (\"a\" = (select currval(pg_get_serial_sequence($1, $2)::regclass))) or (\"b\" = $3) limit $4"]

-- ── SQL text ─────────────────────────────────────────────────────────────

--| The server hears the statement with its values, and answers these
--| rows of `who`.
def Sql.Tests.heard (statement: Sql.Statement) (rows: List Text): Net.Exchange :=
  Sql.Tests.asked [] [{ statement }] [Postgres.Tests.gave rows, Postgres.Tests.ready Idle]

test "Sql.overPostgres: a written statement is sent as its text with the values apart, and its rows are read" :=
  Sql.Tests.talk 3
    [Sql.Tests.heard (Sql.Meant.exampleOthers.statement "ada") ["bob", "cy"], Postgres.Tests.goodbye]
    (() => Text.join (Sql.Meant.exampleOthers.fetch "ada") ',')
    == ("bob,cy", [])

test "Sql.overPostgres: a statement with a meaning is sent the same; the database never sees the meaning" :=
  Sql.Tests.talk 3 [Sql.Tests.heard (Sql.Meant.exampleOthers.statement "ada") ["cy"], Postgres.Tests.goodbye] (() =>
    Text.join ((Sql.Meant.exampleOthers.meaning (_ _ (_: ()) => ["nobody"])).fetch "ada") ',')
    == ("cy", [])
