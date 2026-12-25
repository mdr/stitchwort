import Postgres.SignInWith (NoPasswordSent, Password, PasswordSentInTheClear)
import Postgres.Ended (Saved, Declined, NotSaved, NobodyKnows)
import Postgres.Status (Idle, InTransaction, FailedTransaction)

-- Tests of `Postgres.Connection` (Postgres/Connection.sw) against scripted
-- servers: each test says what the server is to hear, byte for byte, and
-- what it answers, and ends by comparing where the client left that script
-- with nowhere. The sign-in and the select are the bytes a real
-- PostgreSQL 18.7 sent (Postgres/Tests.sw); the rest are built here.
-- docs/reviews/postgres-conformance runs the same things against a real server.

def Postgres.Tests.desk: Postgres.Settings :=
  { address = { host = "db.internal", port = 5432 }, user = "desk", database = "desk" }

--| A message with nothing in it.
def Postgres.Tests.bare (tag: Nat): Bytes := Postgres.Wire.framed tag Bytes.empty

--| ReadyForQuery saying `status`.
def Postgres.Tests.ready (status: Postgres.Status): Bytes :=
  Postgres.Wire.framed 90
    (Bytes.fromNats [
      match status with
        | Idle => 73
        | InTransaction => 84
        | FailedTransaction => 69
    ])

--| A statement that gave no rows, answered with `tag`.
def Postgres.Tests.did (tag: Text): Bytes := Bytes.concat [
  Postgres.Tests.bare 49,
  Postgres.Tests.bare 50,
  Postgres.Tests.bare 110,
  Postgres.Wire.framed 67 (tag.utf8.append Postgres.Wire.zero)
]

--| A statement that gave rows of one text column, `who`.
def Postgres.Tests.gave (rows: List Text): Bytes :=
  let column := Bytes.concat ["who".utf8, Bytes.fromNats [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 25, 0, 0, 0, 0, 0, 0, 0, 0]]
  Bytes.concat
    ([Postgres.Tests.bare 49, Postgres.Tests.bare 50, Postgres.Wire.framed 84 ((Postgres.Wire.int16 1).append column)]
      ++ rows.map (row =>
        Postgres.Wire.framed 68 (Bytes.concat [Postgres.Wire.int16 1, Postgres.Wire.int32 row.utf8.length, row.utf8]))
      ++ [Postgres.Wire.framed 67 ("SELECT ${rows.length}".utf8.append Postgres.Wire.zero)])

--| An error with this code.
def Postgres.Tests.erred (code: Text): Bytes :=
  Postgres.Wire.framed 69 ("SERROR\u{0}C${code}\u{0}Msomething about the row saw\u{0}\u{0}".utf8)

--| The server hears these statements in one write, then does `does`.
def Postgres.Tests.on (queries: List Text) (does: List Net.Step): Net.Exchange :=
  { hears = (Postgres.Exchange.write (queries.map (text => (text, [])))).getOr Bytes.empty, does }

--| The server hears these statements in one write, then says `says`.
def Postgres.Tests.hears (queries: List Text) (says: List Bytes): Net.Exchange :=
  Postgres.Tests.on queries [Net.Step.Says (Bytes.concat says)]

--| The start of every conversation: the start-up message, answered as a
--| real server that trusts answered it.
def Postgres.Tests.hello: Net.Exchange := {
  hears = Postgres.Tests.desk.startup.toBytes.getOr Bytes.empty,
  does = Net.Step.inPieces 7 Postgres.Tests.Real.startAnswered
}

def Postgres.Tests.goodbye: Net.Exchange := { hears = Postgres.Tests.Real.terminateSent, does = [] }

--| Runs `prog` on a connection to a server that keeps to `script` after
--| the start, and closes it: what `prog` gave, and where the client left
--| the script (nowhere, if it kept to it and said goodbye).
def Postgres.Tests.talk
    (script: List Net.Exchange) (prog: Postgres.Connection → {Net, Clock} (Text, Postgres.Connection)):
    (Text, List Net.Unexpected) :=
  Clock.fixed (Instant.ofSeconds 0) (() =>
    Net.expecting [[Postgres.Tests.hello, ..script]] (() =>
      match Entropy.predictable 0 (() => Postgres.connect Postgres.Tests.desk) with
        | Err failure => failure.describe
        | Ok connection =>
          let (said, after) := prog connection
          let closed := after.close
          if closed.isOpen then "still open" else said))

--| An answer, or a failure, in a line.
def Postgres.Tests.line (answer: Result (List Postgres.Answer) Postgres.Failure): Text := match answer with
  | Ok answers => (answers.map (one => "${one.tag} ${one.rows.map (.map (.getOr "null"))}")).joinWith "; "
  | Err failure => failure.describe

--| Runs each list of statements as one write, and says how each ended.
def Postgres.Tests.runs (writes: List (List Text)) (connection: Postgres.Connection):
    {Net, Clock} (Text, Postgres.Connection) :=
  writes.foldLeft ("", connection) ((sofar, link) texts =>
    let (answer, after) := link.run (texts.map Postgres.Query.plain)
    (sofar ++ "[" ++ Postgres.Tests.line answer ++ "]", after))

test "Postgres.connect: signs in to a real server's bytes, asks, and says goodbye" :=
  Postgres.Tests.talk
    [
      { hears = Postgres.Tests.Real.selectSent, does = Net.Step.inPieces 5 Postgres.Tests.Real.selectAnswered },
      Postgres.Tests.goodbye
    ]
    (connection =>
      let (answer, after) := connection.ask (Postgres.Query.plain "select * from \"tools\" order by id")
      ("${connection.server.lookup "server_version"} ${Postgres.Tests.line (answer.map (one => [one]))}", after))
    == ("Some \"18.7\" SELECT 2 [[\"1\", \"saw\", \"2\", \"0\"], [\"3\", \"axe\", \"1\", \"0\"]]", [])

test "Postgres.Connection.run: a refused statement leaves the connection usable, and prints none of the row" :=
  Postgres.Tests.talk
    [
      Postgres.Tests.hears ["select 1 / 0"] [Postgres.Tests.erred "22012", Postgres.Tests.ready Idle],
      Postgres.Tests.hears ["insert into t values (1)", "select who from t"] [
        Postgres.Tests.did "INSERT 0 1",
        Postgres.Tests.gave ["ada", "bob"],
        Postgres.Tests.ready Idle
      ],
      Postgres.Tests.goodbye
    ]
    (Postgres.Tests.runs [["select 1 / 0"], ["insert into t values (1)", "select who from t"]])
    == ("[error 22012][INSERT 0 1 []; SELECT 2 [[\"ada\"], [\"bob\"]]]", [])

test "Postgres.Connection.run: an answer never finished, silence, hanging up, nonsense and a reset each close the connection, which then says so" :=
  [
    [Net.Step.Says (Postgres.Tests.gave ["ada"])],
    [Net.Step.Says (Postgres.Tests.bare 49)],
    [Net.Step.Says (Postgres.Tests.bare 49), Net.Step.HangsUp],
    [Net.Step.Says "HTTP/1.1 400 Bad Request".utf8],
    [Net.Step.Resets]
  ].map
    (does =>
      (Postgres.Tests.talk
        [Postgres.Tests.on ["select who from t"] does]
        (Postgres.Tests.runs [["select who from t"], ["select 2"]])).fst)
    == ["[the connection was lost: no whole answer came in time][the connection is closed]",
      "[the connection was lost: no whole answer came in time][the connection is closed]",
      "[the connection was lost: the server hung up][the connection is closed]",
      "[the connection was lost: the server sent a message of unknown type 72][the connection is closed]",
      "[the connection was lost: the network failed: PeerGone][the connection is closed]"]

test "Postgres.Connection.run: a row before its columns is out of step" :=
  (Postgres.Tests.talk
    [Postgres.Tests.on ["select who from t"] [Net.Step.Says (Postgres.Wire.framed 68 (Postgres.Wire.int16 0))]]
    (Postgres.Tests.runs [["select who from t"], ["select 2"]])).fst
    == "[the connection was lost: the server broke the protocol's order: DataRow came while waiting for ParseComplete][the connection is closed]"

test "Postgres.Connection.run: a connection the server closed while idle is found before anything is sent" :=
  Postgres.Tests.talk
    [{ hears = Bytes.empty, does = [Net.Step.HangsUp] }]
    (Postgres.Tests.runs [["insert into t values (1)"], ["select 2"]])
    == ("[the connection was found closed; nothing was sent][the connection is closed]", [])

test "Postgres.Connection.run: a notice or a changed setting while idle is passed over, and an error is not" :=
  let notice := Postgres.Wire.framed 78 "SNOTICE\u{0}C00000\u{0}Mhello\u{0}\u{0}".utf8
  let setting := Postgres.Wire.framed 83 "TimeZone\u{0}UTC\u{0}".utf8
  Postgres.Tests.talk
    [
      { hears = Bytes.empty, does = [Net.Step.Says (notice.append setting)] },
      Postgres.Tests.hears ["select 2"] [Postgres.Tests.did "SELECT 0", Postgres.Tests.ready Idle],
      Postgres.Tests.goodbye
    ]
    (Postgres.Tests.runs [["select 2"]])
    == ("[SELECT 0 []]", [])
    ∧ (Postgres.Tests.talk
      [{ hears = Bytes.empty, does = [Net.Step.Says (Postgres.Tests.erred "57P01")] }]
      (Postgres.Tests.runs [["select 2"]])).fst
      == "[the connection was found closed; nothing was sent]"

--| What one statement comes to against a server that takes `seconds`
--| before each half of its answer, on a clock that the waiting moves.
def Postgres.Tests.slow (seconds: Nat): Text := Postgres.Tests.slowUnder Postgres.Tests.desk seconds []

--| [`Postgres.Tests.slow`] for a client with these settings, which the
--| server hears say `meanwhile` while it is at work.
def Postgres.Tests.slowUnder (settings: Postgres.Settings) (seconds: Nat) (meanwhile: List Net.Exchange): Text :=
  let wait := Net.Step.Waits (Duration.ofSeconds seconds)
  let server := Net.Exchange.peer [
    Postgres.Tests.hello,
    Postgres.Tests.on ["select 2"] [
      wait,
      Net.Step.Says (Postgres.Tests.did "SELECT 0"),
      wait,
      Net.Step.Says (Postgres.Tests.ready Idle)
    ],
    ..meanwhile ++ [Postgres.Tests.goodbye]
  ]
  (Clock.fixed (Instant.ofSeconds 0) (() =>
    Net.answeringTimed Net.Faults.none [server] (() =>
      match Entropy.predictable 0 (() => Postgres.connect settings) with
        | Err failure => failure.describe
        | Ok connection =>
          let (said, after) := Postgres.Tests.runs [["select 2"]] connection
          let _ := after.close
          said))).fst

test "Postgres.Connection.run: the limit is on the whole answer, however steadily its pieces come" :=
  Postgres.Tests.slow 10 == "[SELECT 0 []]"
    ∧ Postgres.Tests.slow 20 == "[the connection was lost: no whole answer came in time]"

test "Postgres.Connection.run: with `probeEvery` a slow answer is waited for, and the connection tried with a Flush meanwhile" :=
  let flush: Net.Exchange := { hears = Postgres.Tests.bare 72, does = [] }
  let patient := { Postgres.Tests.desk | probeEvery = Some (Duration.ofSeconds 30) }
  Postgres.Tests.slowUnder patient 40 [flush, flush] == "[SELECT 0 []]"
    ∧ Postgres.Tests.slowUnder { patient | probeEvery = Some (Duration.ofSeconds 0) } 1 [flush] == "[SELECT 0 []]"

test "Postgres.Connection.runPlacing: a refusal says which statement met it, or that it came at the end" :=
  let placed := (says: List Bytes) =>
    (Postgres.Tests.talk [Postgres.Tests.hears ["one", "two"] says, Postgres.Tests.goodbye] (connection =>
      let (answer, after) := connection.runPlacing [Postgres.Query.plain "one", Postgres.Query.plain "two"]
      match answer with
        | Ok _ => ("answered", after)
        | Err { failure, place } => ("${failure.describe} ${place}", after)))
  placed [Postgres.Tests.erred "42601", Postgres.Tests.ready Idle] == ("error 42601 Some 0", [])
    ∧ placed [Postgres.Tests.did "INSERT 0 1", Postgres.Tests.erred "23505", Postgres.Tests.ready Idle]
      == ("error 23505 Some 1", [])
    ∧ placed [
      Postgres.Tests.did "INSERT 0 1",
      Postgres.Tests.did "INSERT 0 1",
      Postgres.Tests.erred "23503",
      Postgres.Tests.ready Idle
    ]
      == ("error 23503 Some 2", [])

test "Postgres.Connection.run: a statement with a zero byte is not sent, and the connection stays" :=
  Postgres.Tests.talk
    [
      Postgres.Tests.hears ["select 2"] [Postgres.Tests.did "SELECT 0", Postgres.Tests.ready Idle],
      Postgres.Tests.goodbye
    ]
    (Postgres.Tests.runs [["select 1\u{0}; drop table t"], ["select 2"]])
    == ("[a statement can't be sent: it holds a zero byte or too many values][SELECT 0 []]", [])

--| What a connection attempt comes to against a server that answers the
--| start-up message with `says`, and everything the client sent.
def Postgres.Tests.signIn (settings: Postgres.Settings) (says: Bytes): (Text, Text) :=
  let (said, callers) := Clock.fixed (Instant.ofSeconds 0) (() =>
    Net.answering [heard => if heard.isEmpty then [] else [Net.Step.Says says]] (() =>
      match Entropy.predictable 0 (() => Postgres.connect settings) with
        | Err failure => failure.describe
        | Ok connection =>
          let _ := connection.close
          "signed in"))
  (said, (callers.map (.heard)).joinWith "")

test "Postgres.connect: a password is sent only when the settings say the link may carry it" :=
  let asks := Postgres.Wire.framed 82 (Postgres.Wire.int32 3)
  let open := { Postgres.Tests.desk | signIn = PasswordSentInTheClear (Secret.of "hunter2") }
  let refused := Postgres.Tests.signIn Postgres.Tests.desk asks
  let sent := Postgres.Tests.signIn open asks
  refused.fst == "the server asks for a password, and the settings send none"
    ∧ !(refused.snd.contains "hunter2")
    ∧ sent.snd.contains "hunter2"
    ∧ !("${open}".contains "hunter2")

test "Postgres.connect: SCRAM with no password to give, a refusal is a value, and so is nobody listening" :=
  let scram := Postgres.Wire.framed 82 ((Postgres.Wire.int32 10).append "SCRAM-SHA-256\u{0}\u{0}".utf8)
  (Postgres.Tests.signIn Postgres.Tests.desk scram).fst == "the server asks for a password, and the settings send none"
    ∧ (Postgres.Tests.signIn Postgres.Tests.desk (Postgres.Tests.erred "28000")).fst == "sign-in refused: error 28000"
    ∧ (Postgres.Tests.signIn Postgres.Tests.desk "HTTP/1.1 400".utf8).fst
      == "signing in didn't finish: the server sent a message of unknown type 72"
    ∧ (Clock.fixed (Instant.ofSeconds 0) (() =>
      Net.expecting [] (() =>
        match Entropy.predictable 0 (() => Postgres.connect Postgres.Tests.desk) with
          | Err failure => failure.describe
          | Ok _ => "connected"))).fst
      == "can't connect: Refused"

-- Transactions

--| Books the last seat for `who`: refuses if one is taken.
def Postgres.Tests.lastSeat (who: Text) (): {Postgres.Asking, Throw Text} Nat :=
  let taken := (Postgres.Asking.ask (Postgres.Query.plain "select who from seats")).rows.length
  if 1 ≤ taken then Throw.throw "no seats left"
  let _ := Postgres.Asking.ask (Postgres.Query.plain "insert into seats values ('${who}')")
  taken + 1

--| How a booking ended, in a line.
def Postgres.Tests.ended: Postgres.Ended Text Nat → Text
  | Saved seat => "saved: seat ${seat}"
  | Declined why => "declined: ${why}"
  | NotSaved why => "not saved: ${why.describe}"
  | NobodyKnows why => "nobody knows: ${why.describe}"

--| Books the last seat for ada in a transaction of `tries` tries, then
--| asks one more thing if the connection is still open.
def Postgres.Tests.booking (tries: Nat) (connection: Postgres.Connection): {Net, Clock} (Text, Postgres.Connection) :=
  let (ended, after) := connection.transaction (tries := tries) (Postgres.Tests.lastSeat "ada")
  (Postgres.Tests.ended ended, after)

def Postgres.Tests.begin: List Text := ["BEGIN ISOLATION LEVEL SERIALIZABLE", "SAVEPOINT body", "select who from seats"]

def Postgres.Tests.begun (rows: List Text): List Bytes := [
  Postgres.Tests.did "BEGIN",
  Postgres.Tests.did "SAVEPOINT",
  Postgres.Tests.gave rows,
  Postgres.Tests.ready InTransaction
]

def Postgres.Tests.insert: List Text := ["insert into seats values ('ada')"]

def Postgres.Tests.inserted: List Bytes := [Postgres.Tests.did "INSERT 0 1", Postgres.Tests.ready InTransaction]

def Postgres.Tests.conflict (status: Postgres.Status): List Bytes :=
  [Postgres.Tests.erred "40001", Postgres.Tests.ready status]

test "Postgres.Connection.transaction: with nobody else about, one write more than its statements" :=
  Postgres.Tests.talk
    [
      Postgres.Tests.hears Postgres.Tests.begin (Postgres.Tests.begun []),
      Postgres.Tests.hears Postgres.Tests.insert Postgres.Tests.inserted,
      Postgres.Tests.hears ["COMMIT"] [Postgres.Tests.did "COMMIT", Postgres.Tests.ready Idle],
      Postgres.Tests.goodbye
    ]
    (Postgres.Tests.booking 3)
    == ("saved: seat 1", [])

test "Postgres.Connection.transaction: a conflict at a statement rolls back and runs the body again, which may then refuse" :=
  Postgres.Tests.talk
    [
      Postgres.Tests.hears Postgres.Tests.begin (Postgres.Tests.begun []),
      Postgres.Tests.hears Postgres.Tests.insert (Postgres.Tests.conflict FailedTransaction),
      Postgres.Tests.hears ["ROLLBACK"] [Postgres.Tests.did "ROLLBACK", Postgres.Tests.ready Idle],
      Postgres.Tests.hears Postgres.Tests.begin (Postgres.Tests.begun ["rival"]),
      Postgres.Tests.hears ["ROLLBACK TO SAVEPOINT body", "COMMIT"] [
        Postgres.Tests.did "ROLLBACK",
        Postgres.Tests.did "COMMIT",
        Postgres.Tests.ready Idle
      ],
      Postgres.Tests.goodbye
    ]
    (Postgres.Tests.booking 3)
    == ("declined: no seats left", [])

test "Postgres.Connection.transaction: a conflict at COMMIT sends no ROLLBACK and runs the body again" :=
  Postgres.Tests.talk
    [
      Postgres.Tests.hears Postgres.Tests.begin (Postgres.Tests.begun []),
      Postgres.Tests.hears Postgres.Tests.insert Postgres.Tests.inserted,
      Postgres.Tests.hears ["COMMIT"] (Postgres.Tests.conflict Idle),
      Postgres.Tests.hears Postgres.Tests.begin (Postgres.Tests.begun []),
      Postgres.Tests.hears Postgres.Tests.insert Postgres.Tests.inserted,
      Postgres.Tests.hears ["COMMIT"] [Postgres.Tests.did "COMMIT", Postgres.Tests.ready Idle],
      Postgres.Tests.goodbye
    ]
    (Postgres.Tests.booking 3)
    == ("saved: seat 1", [])

test "Postgres.Connection.transaction: a refusal is believed only once committed, and a conflict there runs the body again" :=
  Postgres.Tests.talk
    [
      Postgres.Tests.hears Postgres.Tests.begin (Postgres.Tests.begun ["rival"]),
      Postgres.Tests.hears ["ROLLBACK TO SAVEPOINT body", "COMMIT"] [
        Postgres.Tests.did "ROLLBACK",
        Postgres.Tests.erred "40001",
        Postgres.Tests.ready Idle
      ],
      Postgres.Tests.hears Postgres.Tests.begin (Postgres.Tests.begun []),
      Postgres.Tests.hears Postgres.Tests.insert Postgres.Tests.inserted,
      Postgres.Tests.hears ["COMMIT"] [Postgres.Tests.did "COMMIT", Postgres.Tests.ready Idle],
      Postgres.Tests.goodbye
    ]
    (Postgres.Tests.booking 3)
    == ("saved: seat 1", [])

test "Postgres.Connection.transaction: a conflict on every try ends it, with nothing saved and the connection idle" :=
  Postgres.Tests.talk
    [
      Postgres.Tests.hears Postgres.Tests.begin (Postgres.Tests.conflict FailedTransaction),
      Postgres.Tests.hears ["ROLLBACK"] [Postgres.Tests.did "ROLLBACK", Postgres.Tests.ready Idle],
      Postgres.Tests.hears Postgres.Tests.begin (Postgres.Tests.begun []),
      Postgres.Tests.hears Postgres.Tests.insert [Postgres.Tests.erred "40P01", Postgres.Tests.ready FailedTransaction],
      Postgres.Tests.hears ["ROLLBACK"] [Postgres.Tests.did "ROLLBACK", Postgres.Tests.ready Idle],
      Postgres.Tests.goodbye
    ]
    (Postgres.Tests.booking 2)
    == ("not saved: the transaction met a conflict on each of its 2 tries; nothing of it was saved", [])

test "Postgres.Connection.transaction: a COMMIT whose answer is lost is nobody-knows, and is never run again" :=
  Postgres.Tests.talk
    [
      Postgres.Tests.hears Postgres.Tests.begin (Postgres.Tests.begun []),
      Postgres.Tests.hears Postgres.Tests.insert Postgres.Tests.inserted,
      Postgres.Tests.on ["COMMIT"] [Net.Step.HangsUp]
    ]
    (Postgres.Tests.booking 3)
    == ("nobody knows: the server hung up", [])

test "Postgres.Connection.transaction: a connection lost before COMMIT saved nothing, and says so" :=
  Postgres.Tests.talk
    [
      Postgres.Tests.hears Postgres.Tests.begin (Postgres.Tests.begun []),
      Postgres.Tests.on Postgres.Tests.insert [Net.Step.HangsUp]
    ]
    (Postgres.Tests.booking 3)
    == ("not saved: the connection was lost: the server hung up", [])

test "Postgres.Connection.transaction: any other error ends it, rolled back, and it is not run again" :=
  Postgres.Tests.talk
    [
      Postgres.Tests.hears Postgres.Tests.begin (Postgres.Tests.begun []),
      Postgres.Tests.hears Postgres.Tests.insert [Postgres.Tests.erred "23503", Postgres.Tests.ready FailedTransaction],
      Postgres.Tests.hears ["ROLLBACK"] [Postgres.Tests.did "ROLLBACK", Postgres.Tests.ready Idle],
      Postgres.Tests.goodbye
    ]
    (Postgres.Tests.booking 3)
    == ("not saved: error 23503", [])

--| One run of the booking whose insert is refused with `code`.
def Postgres.Tests.clashed (code: Text): List Net.Exchange := [
  Postgres.Tests.hears Postgres.Tests.begin (Postgres.Tests.begun []),
  Postgres.Tests.hears Postgres.Tests.insert [Postgres.Tests.erred code, Postgres.Tests.ready FailedTransaction],
  Postgres.Tests.hears ["ROLLBACK"] [Postgres.Tests.did "ROLLBACK", Postgres.Tests.ready Idle]
]

--| A run of the booking that finds the seat taken.
def Postgres.Tests.refusing: List Net.Exchange := [
  Postgres.Tests.hears Postgres.Tests.begin (Postgres.Tests.begun ["rival"]),
  Postgres.Tests.hears ["ROLLBACK TO SAVEPOINT body", "COMMIT"] [
    Postgres.Tests.did "ROLLBACK",
    Postgres.Tests.did "COMMIT",
    Postgres.Tests.ready Idle
  ],
  Postgres.Tests.goodbye
]

test "Postgres.Connection.transaction: a unique or an exclusion constraint's error runs the body again, which may then see the row" :=
  let ended := (code: Text) =>
    Postgres.Tests.talk (Postgres.Tests.clashed code ++ Postgres.Tests.refusing) (Postgres.Tests.booking 3)
  ended "23505" == ("declined: no seats left", []) ∧ ended "23P01" == ("declined: no seats left", [])

test "Postgres.Connection.transaction: such an error at COMMIT, from a constraint checked only there, runs the body again" :=
  Postgres.Tests.talk
    ([
      Postgres.Tests.hears Postgres.Tests.begin (Postgres.Tests.begun []),
      Postgres.Tests.hears Postgres.Tests.insert Postgres.Tests.inserted,
      Postgres.Tests.hears ["COMMIT"] [Postgres.Tests.erred "23505", Postgres.Tests.ready Idle]
    ]
      ++ Postgres.Tests.refusing)
    (Postgres.Tests.booking 3)
    == ("declined: no seats left", [])

test "Postgres.Connection.transaction: such an error is run again twice at most, whatever `tries` says; conflicts between don't count" :=
  let refused := Postgres.Tests.clashed "23505"
  let ended := (tries: Nat) (runs: List Net.Exchange) =>
    Postgres.Tests.talk (runs ++ [Postgres.Tests.goodbye]) (Postgres.Tests.booking tries)
  ended 9 (refused ++ refused ++ refused) == ("not saved: error 23505", [])
    ∧ ended 9 (refused ++ Postgres.Tests.clashed "40001" ++ refused ++ refused) == ("not saved: error 23505", [])
    ∧ ended 2 (refused ++ refused) == ("not saved: error 23505", [])

test "Postgres.Connection.transaction: a COMMIT answered ROLLBACK saved nothing" :=
  Postgres.Tests.talk
    [
      Postgres.Tests.hears Postgres.Tests.begin (Postgres.Tests.begun []),
      Postgres.Tests.hears Postgres.Tests.insert Postgres.Tests.inserted,
      Postgres.Tests.hears ["COMMIT"] [Postgres.Tests.did "ROLLBACK", Postgres.Tests.ready Idle],
      Postgres.Tests.goodbye
    ]
    (Postgres.Tests.booking 3)
    == ("not saved: the server rolled the transaction back", [])

test "Postgres.Connection.transaction: a body that asks nothing sends nothing" :=
  Postgres.Tests.talk [Postgres.Tests.goodbye] (connection =>
    let (ended, after) := connection.transaction (tries := 3) (() => (7: Nat))
    (Postgres.Tests.ended ended, after))
    == ("saved: seat 7", [])

--| Books a seat, and inside it tries a second booking that refuses.
def Postgres.Tests.twoBookings (): {Postgres.Asking} Nat :=
  let _ := Postgres.Asking.ask (Postgres.Query.plain "insert into seats values ('ada')")
  match Postgres.inner (Postgres.Tests.lastSeat "bob") with
    | Ok seat => seat
    | Err _ => 100

test "Postgres.inner: a refusal inside takes back its own writes, and the outer body goes on" :=
  Postgres.Tests.talk
    [
      Postgres.Tests.hears
        ["BEGIN ISOLATION LEVEL SERIALIZABLE", "SAVEPOINT body", "insert into seats values ('ada')"]
        [
          Postgres.Tests.did "BEGIN",
          Postgres.Tests.did "SAVEPOINT",
          Postgres.Tests.did "INSERT 0 1",
          Postgres.Tests.ready InTransaction
        ],
      Postgres.Tests.hears ["SAVEPOINT inner"] [Postgres.Tests.did "SAVEPOINT", Postgres.Tests.ready InTransaction],
      Postgres.Tests.hears ["select who from seats"] [Postgres.Tests.gave ["ada"], Postgres.Tests.ready InTransaction],
      Postgres.Tests.hears ["ROLLBACK TO SAVEPOINT inner"] [
        Postgres.Tests.did "ROLLBACK",
        Postgres.Tests.ready InTransaction
      ],
      Postgres.Tests.hears ["RELEASE SAVEPOINT inner"] [
        Postgres.Tests.did "RELEASE",
        Postgres.Tests.ready InTransaction
      ],
      Postgres.Tests.hears ["COMMIT"] [Postgres.Tests.did "COMMIT", Postgres.Tests.ready Idle],
      Postgres.Tests.goodbye
    ]
    (connection =>
      let (ended, after) := connection.transaction (tries := 3) Postgres.Tests.twoBookings
      (Postgres.Tests.ended ended, after))
    == ("saved: seat 100", [])

test "Postgres.Connection.transaction: a body that ends the transaction itself is stopped" :=
  (Postgres.Tests.talk
    [
      Postgres.Tests.hears ["BEGIN ISOLATION LEVEL SERIALIZABLE", "SAVEPOINT body", "COMMIT"] [
        Postgres.Tests.did "BEGIN",
        Postgres.Tests.did "SAVEPOINT",
        Postgres.Tests.did "COMMIT",
        Postgres.Tests.ready Idle
      ],
      Postgres.Tests.goodbye
    ]
    (connection =>
      let (ended, after) := connection.transaction (tries := 3) (() =>
        let _ := Postgres.Asking.ask (Postgres.Query.plain "COMMIT")
        let _ := Postgres.Asking.ask (Postgres.Query.plain "insert into seats values ('ada')")
        (1: Nat))
      (Postgres.Tests.ended ended, after)))
    == ("not saved: a statement in a transaction's body ended the transaction itself", [])

test "Postgres.connected: the connection is closed after the body, and when the body fails" :=
  let run := (body: Postgres.Connection → {Net, Clock, Fail} Text) =>
    Clock.fixed (Instant.ofSeconds 0) (() =>
      Net.expecting [[Postgres.Tests.hello, Postgres.Tests.goodbye]] (() =>
        Fail.toResult (() =>
          Entropy.predictable 0 (() => (Postgres.connected Postgres.Tests.desk body).map (text => text)))))
  (run (_ => "done")).snd == []
    ∧ (run (_ => Fail.fail "the body gave up")).snd == []
    ∧ ((run (_ => Fail.fail "the body gave up")).fst |> matches | Err "the body gave up")

--| What `Postgres.Settings.fromEnv "DESK_DB"` gives under these variables:
--| where the database is, who signs in and how, or the failure.
def Postgres.Tests.fromEnv (variables: List (Text, Text)): Result (Text, Nat, Text, Text, Text) Text :=
  Env.fixed variables (() =>
    Fail.toResult (() =>
      let settings := Postgres.Settings.fromEnv "DESK_DB"
      let signIn := match settings.signIn with
        | NoPasswordSent => "no password"
        | Password password => "scram ${password.reveal}"
        | PasswordSentInTheClear _ => "in the clear"
      (settings.address.host, settings.address.port, settings.user, settings.database, signIn)))

test "Postgres.Settings.fromEnv: only the user must be given, and every variable is read when it is set" :=
  Postgres.Tests.fromEnv [("DESK_DB_USER", "desk")] == Ok ("127.0.0.1", 5432, "desk", "desk", "no password")
    ∧ Postgres.Tests.fromEnv [
      ("DESK_DB_HOST", "db.internal"),
      ("DESK_DB_PORT", "6543"),
      ("DESK_DB_USER", "desk"),
      ("DESK_DB_NAME", "bookings"),
      ("DESK_DB_PASSWORD", "hunter2")
    ]
      == Ok ("db.internal", 6543, "desk", "bookings", "scram hunter2")

test "Postgres.Settings.fromEnv: a missing user and a bad value fail naming the variable, and never show the password" :=
  let secret := ("DESK_DB_PASSWORD", "hunter2")
  Postgres.Tests.fromEnv [secret] == Err "DESK_DB_USER is not set: it says who to sign in to the database as"
    ∧ Postgres.Tests.fromEnv [secret, ("DESK_DB_USER", "desk"), ("DESK_DB_PORT", "70000")]
      == Err "DESK_DB_PORT: expected a number up to 65535, got '70000'"
    ∧ Postgres.Tests.fromEnv [secret, ("DESK_DB_USER", "desk"), ("DESK_DB_PORT", "five")]
      == Err "DESK_DB_PORT: expected a number up to 65535, got 'five'"
    ∧ Postgres.Tests.fromEnv [secret, ("DESK_DB_USER", "")] == Err "DESK_DB_USER is set and empty"
    ∧ Postgres.Tests.fromEnv [secret, ("DESK_DB_USER", "desk"), ("DESK_DB_HOST", "")]
      == Err "DESK_DB_HOST is set and empty"
    ∧ Postgres.Tests.fromEnv [secret, ("DESK_DB_USER", "desk"), ("DESK_DB_NAME", "")]
      == Err "DESK_DB_NAME is set and empty"
