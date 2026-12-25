import Postgres.Frontend (Startup, Flush, Terminate)
import Postgres.Reading (More, Message, Refused)
import Postgres.Outcome (Answered, Failed, OutOfStep)
import Postgres.Status (Idle, InTransaction)
import Postgres.SignIn.Step (Listen, Reply, SignedIn, Rejected, NoPassword, UnknownMethod, Abandoned, Astray)
import Postgres.SignInWith (NoPasswordSent, Password, PasswordSentInTheClear)
import Postgres.Scram.Refusal (NoEntropy, PasswordNotAscii)
import Postgres.Lost (HungUp, Silent, Nonsense, Disorder, Network)
import Postgres.Failure (
  Unreachable,
  SignInRejected,
  SignInFailed,
  PasswordWanted,
  NotSupportedYet,
  SignInAbandoned,
  Unsendable,
  StatementRefused,
  Gone,
  Lost,
  Closed,
  OutOfTurn,
  Conflicts
)
import Postgres.Attempt (Returned, Refusing, Stopped)
import Postgres.Ended (Saved, Declined, NotSaved, NobodyKnows)
import Postgres.Closing (Committed, Again, Unsaved, Unanswered)
import Postgres.Verdict (Conflict, Clash, Stays)

--| A connection to a PostgreSQL server over [`Net`]: connecting and
--| signing in, statements, transactions that run again on a conflict, and
--| closing. Every outcome is a value: nothing here fails with `Fail`.
--|
--|   import Std (Clock, Entropy, Net, Postgres, Result)
--|
--|   def count (settings: Postgres.Settings): {Net, Clock, Entropy} Text :=
--|     match Postgres.connect settings with
--|       | Err failure => failure.describe
--|       | Ok connection =>
--|         let (answer, after) := connection.ask { text = "select count(*) from parcels where owner = $1", values = [Some "ada"] }
--|         let _ := after.close
--|         match answer with
--|           | Ok counted => "${counted.rows}"
--|           | Err failure => failure.describe
--|
--| A [`Postgres.Connection`] is a value: each operation gives back the
--| connection as it then is, and the old value is not to be used again.
--| [`Postgres.connected`] is the scope that closes one whatever its body
--| does.
--|
--| **When a statement fails.** The server's refusal of a statement
--| ([`StatementRefused`](Postgres.Failure)) leaves the connection in step and
--| usable. A server that hangs up, is silent past the limit, or breaks the
--| protocol has its connection closed at once ([`Lost`](Postgres.Failure)),
--| and every later use says [`Closed`](Postgres.Failure). After `Lost`
--| nobody knows whether a write outside a transaction was saved.
--|
--| **Waiting as long as it takes.** A limit can't tell a slow statement
--| from a server that has gone, and the server goes on with a statement
--| its client gave up on. For work that may rightly take an hour (a
--| migration, a report) the settings' `probeEvery` waits without a limit
--| and looks after the connection instead: each time that long passes, a
--| Flush is sent, five bytes that a busy server leaves unread and that
--| ask for no answer. The server's machine acknowledges them however busy
--| its statement keeps it. If the machine is gone, or has forgotten the
--| connection, the network says so, and the connection is `Lost`: at once
--| when a machine answers that it knows no such connection, and otherwise
--| when the system stops resending, which takes minutes (13 to 30 on
--| Linux, unless `tcp_retries2` was changed). A server that
--| stops or crashes on a machine that is still up closes the connection
--| itself, and is noticed at once either way. What this doesn't notice is
--| a server process that hangs with its machine still up.
--|
--| **Transactions** ([`Postgres.Connection.transaction`]) are
--| serializable and run their body again when the server takes one back
--| for a conflict, so a body can be reasoned about as if it ran alone
--| (docs/reviews/serializable-rerun.md has the rules and the runs behind
--| them). Statements outside one are serializable transactions of one
--| statement: the connection asks for that level at its start.
--|
--| **Signing in** is by trust, or with a password by SCRAM-SHA-256
--| ([`Postgres.Scram`]): the password is never sent, and the server must
--| prove it knows it, so a server that lets the client in without asking,
--| or asks for the password itself, is refused. A password is sent as it
--| is only when the settings say, in so many words, that the link may
--| carry it. SCRAM needs a nonce nobody can guess, which is why
--| [`Postgres.connect`] says [`Entropy`] in its row. Nothing here is
--| encrypted: see [`Postgres.Scram`] for what a password does and doesn't
--| protect.
--|
--| **The server names the work.** A SCRAM sign-in hashes the password as
--| many times over as the server says (PostgreSQL's `scram_iterations`,
--| 4,096 unless somebody changed it), and that count is also what a guess
--| at the password costs anyone who recorded the sign-in. The settings
--| refuse a count under `scramRoundsAtLeast` (4,096: a server that
--| doesn't know the password could otherwise name 1 and guess cheaply
--| from our answer; lower it only for a server deliberately set lower) or
--| over `scramRoundsAtMost` (1,000,000), before any answer is sent. The
--| upper limit is about a second of work where library code does the
--| hashing ([`Crypto`]: `run`, built programs). Where the definitions run
--| as written (`--js`, `--reference`) an iteration costs some 35 to 60
--| milliseconds, so 4,096 are minutes and the limit would be hours; no
--| program connects there today (`--js` has no sockets), only tests with
--| a scripted server, which should name few iterations and set
--| `scramRoundsAtLeast` to match.
-- docs/proposals/postgres.md §3 and §5; docs/reviews/SW-7860-postgres-session-probe.md
-- is the prototype.
-- Flush: "The Flush message does not cause any specific output to be
-- generated, but forces the backend to deliver any data pending in its
-- output buffers" (postgresql.org/docs/current/protocol-flow.html,
-- "Extended Query"). The default of `tcp_retries2` "corresponds to a
-- duration of approximately between 13 to 30 minutes" (tcp(7)).

--| How to sign in. The server chooses how to ask, and a password sent in
--| the clear is read by anyone on the path, or by whoever answers in the
--| server's place.
type Postgres.SignInWith =
  | NoPasswordSent -- only a server that trusts the connection lets it in
  | Password (password: Secret) -- by SCRAM-SHA-256 only: the password is never sent, and the server must prove it knows it
  | PasswordSentInTheClear (password: Secret) -- the link may carry the password unprotected: this machine's own, or a private one

--| Where a database is and how to talk to it.
type Postgres.Settings = {
  address: Net.Address,
  user: Text,
  database: Text,
  signIn: Postgres.SignInWith := NoPasswordSent,
  connectWithin: Duration := Duration.ofSeconds 5, -- connecting and signing in, each
  replyWithin: Duration := Duration.ofSeconds 30, -- the whole answer to one write
  probeEvery: Option Duration := None, -- with a time (under a second is a second), an answer may take for ever, `replyWithin` doesn't bound it, and this often the connection is tried, to notice one that is gone
  scramRoundsAtLeast: Nat := 4096, -- the fewest iterations a server may name for a SCRAM sign-in (PostgreSQL's default, and what RFC 7677 asks of servers)
  scramRoundsAtMost: Nat := 1000000, -- the most: about a second's work, where the runner has library code for the hashing
  limits: Postgres.Limits := Postgres.Limits.default, -- the most a message may claim to hold
  maxBytes: Nat := 268435456 -- the rows one write's answers may hold in all
}

--| The port a text names: a number up to 65535, in digits and nothing
--| else. `None` is for the caller to refuse, never to guess a port for:
--| the usual one may be another server's.
def Postgres.portOf (written: Text): Option Nat := written.toNat.filter (n => n ≤ 65535)

--| The settings a service reads from its environment, the variables
--| named `prefix` and an underscore before each of:
--|
--| | variable | is | when it isn't set |
--| |---|---|---|
--| | `HOST` | the server's name or address | `127.0.0.1` |
--| | `PORT` | its port, a number up to 65535 | `5432` |
--| | `USER` | who to sign in as | a `Fail`: there is no safe guess |
--| | `NAME` | the database | the user's name |
--| | `PASSWORD` | the password, kept as a [`Secret`] | none is sent |
--|
--| So `Postgres.Settings.fromEnv "SHOP_DB"` reads `SHOP_DB_HOST`,
--| `SHOP_DB_PORT`, `SHOP_DB_USER`, `SHOP_DB_NAME` and `SHOP_DB_PASSWORD`.
--| A variable that is set and can't be right (a port that isn't a number,
--| an empty host, user or name) is a `Fail` that names the variable and,
--| but for the password, shows what it held. The password is never shown.
--|
--| A password is used by SCRAM-SHA-256 only ([`Postgres.SignInWith`]'s
--| `Password`), which never sends it. Everything else has the record's
--| defaults; a service that wants another time limit, or a password sent
--| in the clear over a private link, updates the record it is given, or
--| builds one by hand.
--|
--| ```
--| import Std (Env, Fail, Postgres)
--|
--| def database (): {Env, Fail} Postgres.Settings := Postgres.Settings.fromEnv "SHOP_DB"
--|
--| test "only the user must be given" :=
--|   let read := Env.fixed [("SHOP_DB_USER", "shop")] (() => Fail.toResult database)
--|   read.map (settings => (settings.address.host, settings.address.port, settings.database))
--|     == Ok ("127.0.0.1", 5432, "shop")
--| ```
def Postgres.Settings.fromEnv (prefix: Text): {Env, Fail} Postgres.Settings :=
  let filled := (name written: Text) =>
    if written.isEmpty then Fail.fail "${prefix}_${name} is set and empty" else written
  let host := filled "HOST" (Env.getOr "${prefix}_HOST" "127.0.0.1")
  let port :=
    let written := Env.getOr "${prefix}_PORT" "5432"
    (Postgres.portOf written).orFail "${prefix}_PORT: expected a number up to 65535, got '${written}'"
  let user :=
    filled "USER"
      ((Env.get "${prefix}_USER").orFail "${prefix}_USER is not set: it says who to sign in to the database as")
  let database := filled "NAME" (Env.getOr "${prefix}_NAME" user)
  {
    address = { host, port },
    user,
    database,
    signIn = match Secret.fromEnv "${prefix}_PASSWORD" with
      | Some password => Password password
      | None => NoPasswordSent
  }

--| Why a connection was closed under a write.
type Postgres.Lost =
  | HungUp -- the server closed the connection
  | Silent -- no whole answer came within the limit
  | Nonsense (why: Postgres.Broken) -- bytes that aren't the protocol's
  | Disorder (why: Text) -- a message out of its place
  | Network (error: Net.Error)

--| The reason in a few words, safe to log.
def Postgres.Lost.describe: Postgres.Lost → Text
  | HungUp => "the server hung up"
  | Silent => "no whole answer came in time"
  | Nonsense why => "the server sent ${why.describe}"
  | Disorder why => "the server broke the protocol's order: ${why}"
  | Network error => "the network failed: ${error}"

--| Why an operation on a connection gave no answer.
type Postgres.Failure =
  | Unreachable (error: Net.Error) -- no connection was made
  | SignInRejected (error: Postgres.Error) -- the server refused the user or the database
  | SignInFailed (why: Postgres.Lost) -- signing in didn't finish: the server hung up, was silent, or isn't PostgreSQL
  | PasswordWanted -- the server asks for a password, and the settings send none
  | NotSupportedYet (method: Text) -- the server asks for a sign-in this client can't do yet
  | SignInAbandoned (why: Postgres.Scram.Refusal) -- this client gave up on a password sign-in: the server didn't prove itself, or asked what the settings don't allow
  | Unsendable -- a statement holds a zero byte, or has over 65,535 values: nothing was sent
  | StatementRefused (error: Postgres.Error) -- the server refused a statement; the connection is still good
  | Gone -- the connection was found closed before anything was sent: connecting again is safe
  | Lost (why: Postgres.Lost) -- the connection was closed under a write: whether the write was saved, nobody knows
  | Closed -- the connection had been closed already: nothing was sent
  | OutOfTurn (why: Text) -- the operation doesn't fit the transaction the connection is in: nothing was sent
  | Conflicts (tries: Nat) -- a transaction met a conflict on each of its tries: nothing was saved

--| The failure in a line that is safe to log: codes and names, and none
--| of a statement's values or a row's content.
def Postgres.Failure.describe: Postgres.Failure → Text
  | Unreachable error => "can't connect: ${error}"
  | SignInRejected error => "sign-in refused: ${error.describe}"
  | SignInFailed why => "signing in didn't finish: ${why.describe}"
  | PasswordWanted => "the server asks for a password, and the settings send none"
  | NotSupportedYet method => "the server asks for ${method}, which is not supported yet"
  | SignInAbandoned why => "sign-in abandoned: ${why.describe}"
  | Unsendable => "a statement can't be sent: it holds a zero byte or too many values"
  | StatementRefused error => error.describe
  | Gone => "the connection was found closed; nothing was sent"
  | Lost why => "the connection was lost: ${why.describe}"
  | Closed => "the connection is closed"
  | OutOfTurn why => why
  | Conflicts tries => "the transaction met a conflict on each of its ${tries} tries; nothing of it was saved"

--| One statement: its text with `$1`, `$2`, … where its values go, and
--| the values apart, each as text or `None` for null.
type Postgres.Query = { text: Text, values: List (Option Text) := [] }

--| The query with no values.
def Postgres.Query.plain (text: Text): Postgres.Query := { text }

--| A connection. `socket` is `None` once it is closed; `status` is what
--| the server last said of its transaction.
type Postgres.Connection = {
  settings: Postgres.Settings,
  socket: Option Socket,
  reader: Postgres.Reader,
  status: Postgres.Status,
  server: List (Text, Text) -- the server's settings at sign-in, such as `server_version`
}

--| Whether the connection can still be used.
def Postgres.Connection.isOpen (connection: Postgres.Connection): Bool := connection.socket.isSome

--| What listening ended with: `Ok` with what was waited for, or why the
--| connection is lost.
type Postgres.Heard (a: Type) = {
  result: Result a Postgres.Lost,
  reader: Postgres.Reader
}

--| Feeds `state` the messages the reader holds until `done` gives an
--| answer, a message breaks the protocol, or the reader wants more bytes.
def Postgres.Connection.drain (hear: s → Postgres.Backend → s) (done: s → Option (Result a Postgres.Lost))
    (state: s) (reader: Postgres.Reader):
    (fuel: Nat) → (s, Option (Result a Postgres.Lost), Postgres.Reader)
  | Zero => (state, None, reader)
  | Succ fuel =>
    match reader.next with
      | (More, after) => (state, None, after)
      | (Refused why, after) => (state, Some (Err (Nonsense why)), after)
      | (Message message, after) =>
        let heard := hear state message
        match done heard with
          | Some answer => (heard, Some answer, after)
          | None => Postgres.Connection.drain hear done heard after fuel

--| The microseconds between two probes: the setting's, and at least a
--| second, so that a zero can't make the wait a busy one.
def Postgres.Connection.probeGap (every: Duration): Nat := Nat.max every.toMicros 1000000

--| How long a probe's five bytes may take to leave this machine. They
--| wait only when hours of earlier ones were never acknowledged.
def Postgres.Connection.probeWithin: Duration := Duration.ofSeconds 30

--| Listens on `socket` until `done` gives an answer or `deadline` (on
--| [`Clock.elapsed`], in microseconds) passes. `turns` bounds the
--| receives; each that goes on brought a byte, or was followed by a probe.
--|
--| With `probeEvery` the passing of `deadline` ends nothing: a Flush is
--| sent, to find out whether the connection is still there, and the
--| listening goes on until as long again has passed.
def Postgres.Connection.listen (socket: Socket) (deadline: Nat) (hear: s → Postgres.Backend → s)
    (done: s → Option (Result a Postgres.Lost)) (state: s) (reader: Postgres.Reader) (probeEvery: Option Duration):
    (turns: Nat) → {Net, Clock} Postgres.Heard a
  | Zero => { result = Err Silent, reader }
  | Succ turns =>
    match Postgres.Connection.drain hear done state reader (reader.size + 1) with
      | (_, Some result, after) => { result, reader = after }
      | (heard, None, after) =>
        let left := deadline - (Clock.elapsed ()).toMicros
        let received := if left == 0 then Ok Net.Received.TimedOut else Net.receive (socket, Duration.ofMicros left)
        match received with
          | Ok (Net.Received.Arrived bytes) =>
            Postgres.Connection.listen socket deadline hear done heard (after.feed bytes) probeEvery turns
          | Ok Net.Received.TimedOut =>
            (match probeEvery with
              | None => { result = Err Silent, reader = after }
              | Some every =>
                match Net.send (socket, [Flush.toBytes.getOr Bytes.empty], Postgres.Connection.probeWithin) with
                  | Err error => { result = Err (Network error), reader = after }
                  | Ok _ =>
                    let next := (Clock.elapsed ()).toMicros + Postgres.Connection.probeGap every
                    Postgres.Connection.listen socket next hear done heard after probeEvery turns)
          | Ok Net.Received.Closed => { result = Err HungUp, reader = after }
          | Err error => { result = Err (Network error), reader = after }

--| The most receives one answer is listened to for.
def Postgres.Connection.turns: Nat := 100000000

--| What signing in has come to: nothing yet, or its end.
def Postgres.Connection.signedIn (step: Postgres.SignIn.Step): Option (Result Postgres.SignIn.Step Postgres.Lost) :=
  match step with
    | Listen => None
    | Reply _ => Some (Ok step)
    | Astray why => Some (Err (Disorder why))
    | _ => Some (Ok step)

--| Signs in on a socket whose start-up message has been sent, answering
--| one time fewer than `replies`: once with a password, twice for SCRAM.
def Postgres.Connection.signIn (settings: Postgres.Settings) (socket: Socket)
    (signIn: Postgres.SignIn) (reader: Postgres.Reader):
    (replies: Nat) → {Net, Clock} Result Postgres.Connection Postgres.Failure
  | Zero => Err (SignInFailed (Disorder "the server asked again"))
  | Succ replies =>
    let deadline := (Clock.elapsed ()).toMicros + settings.connectWithin.toMicros
    let heard :=
      Postgres.Connection.listen socket deadline
        (state message => (state.snd.hear message))
        (state => (Postgres.Connection.signedIn state.fst).map (.map (step => (step, state.snd))))
        (Listen, signIn)
        reader
        None
        Postgres.Connection.turns
    match heard.result with
      | Err why => Err (SignInFailed why)
      | Ok (step, after) =>
        match step with
          | SignedIn session =>
            Ok {
              settings,
              socket = Some socket,
              reader = heard.reader,
              status = session.status,
              server = session.settings
            }
          | Rejected error => Err (SignInRejected error)
          | NoPassword => Err PasswordWanted
          | UnknownMethod method => Err (NotSupportedYet method)
          | Abandoned why => Err (SignInAbandoned why)
          | Reply message =>
            match message.toBytes with
              | None => Err Unsendable
              | Some bytes =>
                match Net.send (socket, [bytes], settings.connectWithin) with
                  | Err error => Err (SignInFailed (Network error))
                  | Ok _ => Postgres.Connection.signIn settings socket after heard.reader replies
          | _ => Err (SignInFailed (Disorder "signing in didn't end"))

--| What the start-up message asks for: text as UTF-8, dates in ISO form,
--| times in UTC, and every statement outside a transaction a serializable
--| transaction of its own.
def Postgres.Settings.startup (settings: Postgres.Settings): Postgres.Frontend := Startup [
  ("user", settings.user),
  ("database", settings.database),
  ("client_encoding", "UTF8"),
  ("DateStyle", "ISO"),
  ("TimeZone", "UTC"),
  ("default_transaction_isolation", "serializable")
]

--| How the settings sign in, with a fresh nonce if there is a password.
--| `Password` is refused here, before anything is sent, if the password
--| isn't ASCII or the system gives no random bytes. A password that may be
--| sent in the clear is still used for SCRAM when the server asks for it
--| and there is a nonce.
def Postgres.Settings.signInStart (settings: Postgres.Settings): {Entropy} Result Postgres.SignIn Postgres.Failure :=
  match settings.signIn with
    | NoPasswordSent => Ok (Postgres.SignIn.start None)
    | Password secret =>
      if ¬Postgres.Scram.isAscii secret then Err (SignInAbandoned PasswordNotAscii)
      else
        match Postgres.Scram.Nonce.fresh () with
          | None => Err (SignInAbandoned NoEntropy)
          | Some nonce =>
            Ok (Postgres.SignIn.proving secret False nonce settings.scramRoundsAtLeast settings.scramRoundsAtMost)
    | PasswordSentInTheClear secret =>
      match Postgres.Scram.Nonce.fresh () with
        | None => Ok (Postgres.SignIn.start (Some secret))
        | Some nonce =>
          Ok (Postgres.SignIn.proving secret True nonce settings.scramRoundsAtLeast settings.scramRoundsAtMost)

--| Connects and signs in. On any failure nothing is left open.
--|
--| Every transaction on the connection is serializable, one opened by hand
--| with `BEGIN` too, unless it names another level: it sees the rows as
--| they were at its first statement, so what another session saves
--| meanwhile isn't seen until the next transaction.
def Postgres.connect (settings: Postgres.Settings): {Net, Clock, Entropy} Result Postgres.Connection Postgres.Failure :=
  match (settings.startup.toBytes, settings.signInStart) with
    | (None, _) => Err Unsendable
    | (_, Err failure) => Err failure
    | (Some hello, Ok start) =>
      match Net.connect (settings.address, settings.connectWithin) with
        | Err error => Err (Unreachable error)
        | Ok socket =>
          let signedIn := match Net.send (socket, [hello], settings.connectWithin) with
            | Err error => Err (SignInFailed (Network error))
            | Ok _ =>
              Postgres.Connection.signIn settings socket start (Postgres.Reader.start (limits := settings.limits)) 3
          match signedIn with
            | Ok connection => Ok connection
            | Err failure =>
              Net.close socket
              Err failure

--| The connection, closed at once, with no word to the server.
def Postgres.Connection.drop (connection: Postgres.Connection): {Net} Postgres.Connection :=
  match connection.socket with
    | None => connection
    | Some socket =>
      Net.close socket
      { connection | socket = None }

--| Closes the connection: tells the server (Terminate), then hangs up. On
--| one already closed, nothing. A transaction left open is rolled back by
--| the server.
def Postgres.Connection.close (connection: Postgres.Connection): {Net} Postgres.Connection :=
  match connection.socket with
    | None => connection
    | Some socket =>
      match Terminate.toBytes with
        | Some bytes =>
          let _ := Net.send (socket, [bytes], Duration.ofSeconds 1)
          connection.drop
        | None => connection.drop

--| Why a write of several statements failed, and `place`, the statement
--| the server refused, counted from 0. A `place` equal to the number of
--| statements is the end of the write: every statement had been answered,
--| and saving them was refused (a constraint checked at the end does
--| this). `None` when it wasn't a statement that failed.
type Postgres.Misstep = { failure: Postgres.Failure, place: Option Nat := None }

--| [`Postgres.Connection.exchange`], which also says which statement was
--| refused.
def Postgres.Connection.exchangePlacing (connection: Postgres.Connection) (queries: List Postgres.Query):
    {Net, Clock} (Result (List Postgres.Answer) Postgres.Misstep, Postgres.Connection) :=
  match connection.socket, Postgres.Exchange.write (queries.map (query => (query.text, query.values))) with
    | None, _ => (Err { failure = Closed }, connection)
    | _, None => (Err { failure = Unsendable }, connection)
    | Some socket, Some bytes =>
      let settings := connection.settings
      let wait := match settings.probeEvery with
        | Some every => Postgres.Connection.probeGap every
        | None => settings.replyWithin.toMicros
      let deadline := (Clock.elapsed ()).toMicros + wait
      match Net.send (socket, [bytes], settings.replyWithin) with
        | Err error => (Err { failure = Lost (Network error) }, connection.drop)
        | Ok _ =>
          let heard :=
            Postgres.Connection.listen socket deadline Postgres.Exchange.hear
              (exchange => exchange.outcome.map (outcome => Ok (outcome, exchange.answers.length)))
              (Postgres.Exchange.start queries.length (maxBytes := settings.maxBytes))
              connection.reader
              settings.probeEvery
              Postgres.Connection.turns
          let kept := { connection | reader = heard.reader }
          match heard.result with
            | Err why => (Err { failure = Lost why }, kept.drop)
            | Ok (OutOfStep why, _) => (Err { failure = Lost (Disorder why) }, kept.drop)
            | Ok (Answered answers status, _) => (Ok answers, { kept | status })
            | Ok (Failed error status, answered) =>
              (Err { failure = StatementRefused error, place = Some answered }, { kept | status })

--| Sends `queries` in one write and hears the server out, without looking
--| first. `StatementRefused` leaves the connection usable; `Lost` closes it.
def Postgres.Connection.exchange (connection: Postgres.Connection) (queries: List Postgres.Query):
    {Net, Clock} (Result (List Postgres.Answer) Postgres.Failure, Postgres.Connection) :=
  let (answer, after) := connection.exchangePlacing queries
  (answer.mapError .failure, after)

--| What a look at an idle connection found, hearing `message`: an error
--| means the server is closing it; anything else it volunteers (a notice,
--| a changed setting) is passed over.
def Postgres.Connection.idleHear (dead: Bool) (message: Postgres.Backend): Bool := match message with
  | Postgres.Backend.NoticeResponse _ => dead
  | Postgres.Backend.ParameterStatus _ _ => dead
  | Postgres.Backend.Notification => dead
  | _ => True

--| Looks, without waiting, at a connection that owes no answer: whether
--| the server has hung up or said it is going to. `Gone` closes it.
def Postgres.Connection.look (connection: Postgres.Connection):
    (looks: Nat) → {Net, Clock} (Result () Postgres.Failure, Postgres.Connection)
  | Zero => (Ok (), connection)
  | Succ looks =>
    match connection.socket with
      | None => (Err Closed, connection)
      | Some socket =>
        match Net.receive (socket, Duration.ofMicros 0) with
          | Ok Net.Received.TimedOut => (Ok (), connection)
          | Ok (Net.Received.Arrived bytes) =>
            let fed := connection.reader.feed bytes
            let (_, verdict, after) :=
              Postgres.Connection.drain Postgres.Connection.idleHear
                (dead => if dead then Some (Err HungUp: Result () Postgres.Lost) else None)
                False
                fed
                (fed.size + 1)
            let kept := { connection | reader = after }
            (match verdict with
              | Some _ => (Err Gone, kept.drop)
              | None => kept.look looks)
          | _ => (Err Gone, connection.drop)

--| Runs statements outside a transaction: all of them in one write, each
--| answered in turn. The server takes them as one transaction: at the
--| first it refuses, none is saved and the rest are skipped, and the
--| failure is `StatementRefused` with its error.
--|
--| The connection is looked at first: one the server closed while it was
--| idle is `Gone`, with nothing sent. Inside a transaction opened by hand
--| (a `BEGIN` sent through here) there is no look.
def Postgres.Connection.run (connection: Postgres.Connection) (queries: List Postgres.Query):
    {Net, Clock} (Result (List Postgres.Answer) Postgres.Failure, Postgres.Connection) :=
  let (answer, after) := connection.runPlacing queries
  (answer.mapError .failure, after)

--| [`Postgres.Connection.run`], which also says which statement was
--| refused: for a write of statements somebody wrote as a list, who
--| wants to know which of them to look at.
def Postgres.Connection.runPlacing (connection: Postgres.Connection) (queries: List Postgres.Query):
    {Net, Clock} (Result (List Postgres.Answer) Postgres.Misstep, Postgres.Connection) :=
  if connection.status == Idle then
    (match connection.look 10 with
      | (Err failure, after) => (Err { failure }, after)
      | (Ok _, after) => after.exchangePlacing queries)
  else connection.exchangePlacing queries

--| Runs one statement outside a transaction ([`Postgres.Connection.run`]).
def Postgres.Connection.ask (connection: Postgres.Connection) (query: Postgres.Query):
    {Net, Clock} (Result Postgres.Answer Postgres.Failure, Postgres.Connection) :=
  match connection.run [query] with
    | (Ok [answer], after) => (Ok answer, after)
    | (Ok _, after) => (Err (Lost (Disorder "one statement was not given one answer")), after.drop)
    | (Err failure, after) => (Err failure, after)

--| Runs `body` on a new connection and closes it afterwards: also when
--| the body fails with `Fail`, and then the failure carries on once the
--| connection is closed. `Err` if no connection was made.
--|
--| It can't see a body that is dropped some other way (a handler outside
--| that doesn't resume it): then the connection stays open until the
--| program ends, when the network closes whatever is left
--| (docs/proposals/scopes.md).
def Postgres.connected (settings: Postgres.Settings) (body: Postgres.Connection → {Net, Clock, Entropy, Fail | e} a):
    {Net, Clock, Entropy, Fail | e} Result a Postgres.Failure :=
  match Postgres.connect settings with
    | Err failure => Err failure
    | Ok connection =>
      let outcome := Fail.toResult (() => body connection)
      let _ := connection.close
      match outcome with
        | Ok result => Ok result
        | Err why => Fail.fail why

-- Transactions

--| What a transaction's body may do: ask the database one statement, and
--| be given its answer. There is no error to look at: a statement the
--| server refuses ends the transaction, and the body is not resumed.
ability Postgres.Asking where
  ask: Postgres.Query → {Postgres.Asking} Postgres.Answer

--| Whether the server took the whole transaction back for a reason that
--| running it again can cure: a serialization failure, or a deadlock.
def Postgres.Error.isConflict (error: Postgres.Error): Bool := error.code == "40001" ∨ error.code == "40P01"

--| How one run of a transaction's body ended.
type Postgres.Attempt (r: Type) (a: Type) =
  | Returned (value: a)
  | Refusing (refusal: r)
  | Stopped (failure: Postgres.Failure) -- a statement wasn't answered: the rest of the body was dropped

--| A run of a body, with the connection afterwards and whether `BEGIN`
--| was sent.
type Postgres.Ran (r: Type) (a: Type) = {
  attempt: Postgres.Attempt r a,
  connection: Postgres.Connection,
  begun: Bool
}

--| How a transaction opens.
def Postgres.Connection.begin: Postgres.Query := Postgres.Query.plain "BEGIN ISOLATION LEVEL SERIALIZABLE"

--| One run of `body`. `BEGIN` and a savepoint under the body travel with
--| its first statement, so a body that asks nothing sends nothing. Every
--| answer is seen here before the body sees it: at a refusal, a conflict
--| among them, the rest of the body is dropped, so a body can't swallow
--| one and carry on.
def Postgres.Connection.attempt (connection: Postgres.Connection) (body: () → {Postgres.Asking, Throw r} a):
    {Net, Clock} Postgres.Ran r a :=
  let run: Postgres.Connection → Bool → {Net, Clock} Postgres.Ran r a :=
    handle Throw.toResult body with
      | return outcome => link begun =>
        match outcome with
          | Ok value => { attempt = Returned value, connection = link, begun }
          | Err refusal => { attempt = Refusing refusal, connection = link, begun }
      | Postgres.Asking.ask query, resume => link begun =>
        let queries := if begun then [query] else Postgres.Connection.opening ++ [query]
        match link.exchange queries with
          | (Err failure, after) => { attempt = Stopped failure, connection = after, begun = True }
          | (Ok answers, after) =>
            match answers.last with
              | Some answer if after.status == InTransaction => resume answer after True
              | _ => {
                attempt = Stopped (OutOfTurn "a statement in a transaction's body ended the transaction itself"),
                connection = after,
                begun = True
              }
  run connection False

--| How a transaction ended.
type Postgres.Ended (r: Type) (a: Type) =
  | Saved (value: a) -- the body's value, from the run that was committed
  | Declined (refusal: r) -- the body's refusal, its reads committed and its writes taken back
  | NotSaved (why: Postgres.Failure) -- nothing of it was saved
  | NobodyKnows (why: Postgres.Lost) -- the connection was lost at `COMMIT`: nobody knows whether it was saved

--| The connection with any transaction left open on it rolled back.
def Postgres.Connection.rolledBack (connection: Postgres.Connection): {Net, Clock} Postgres.Connection :=
  if connection.isOpen ∧ connection.status != Idle then (connection.exchange [Postgres.Query.plain "ROLLBACK"]).snd
  else connection

--| Whether the failure is the server taking a whole transaction back for
--| a conflict, so that running it again from its beginning can cure it.
def Postgres.Failure.isConflict: Postgres.Failure → Bool
  | StatementRefused error => error.isConflict
  | _ => False

--| What a failure inside a transaction says of running it again.
type Postgres.Verdict =
  | Conflict -- a conflict with another transaction: it may go through the next time, however many there were
  | Clash -- a constraint refused a row, for one that this transaction may not see: a run again sees it, and if it was there to be seen it refuses each time
  | Stays -- nothing that a run again would change; a lost connection is asked about apart

--| The failure's [`Postgres.Verdict`], by its code alone. A unique
--| (23505) or an exclusion constraint (23P01) refuses a row for one that
--| the transaction can't see, if the other transaction hadn't looked for
--| it first (then it is a 40001), and PostgreSQL doesn't say whether it
--| could be seen.
-- docs/reviews/SW-8278 and SW-8333 have the runs.
def Postgres.Failure.verdict: Postgres.Failure → Postgres.Verdict
  | StatementRefused error =>
    if error.isConflict then Conflict
    else if error.code == "23505" ∨ error.code == "23P01" then Clash
    else Stays
  | _ => Stays

--| Whether to run a transaction again after a [`Postgres.Verdict`]
--| `Clash` or a lost connection, with `left` tries left, when `doubts`
--| runs have ended so before: three may in all, whatever the tries. A
--| clash that stays costs each of them, and a server that hangs costs
--| `replyWithin` each time. The last is told as it is, with the
--| constraint's name.
def Postgres.Connection.worthAnother (doubts left: Nat): Bool := doubts < 2 ∧ 0 < left

--| Whether the failure is the connection itself going: found closed, or
--| lost under a write. Inside a transaction whose `COMMIT` was not yet
--| sent the server then rolls it back, so nothing of it was saved and it
--| may run again on a new connection.
def Postgres.Failure.isLoss: Postgres.Failure → Bool := matches
  | Lost _
  | Gone
  | Closed

--| What opens a transaction, sent with its first statement: `BEGIN`, and
--| a savepoint under the body for a refusal to go back to.
def Postgres.Connection.opening: List Postgres.Query :=
  [Postgres.Connection.begin, Postgres.Query.plain "SAVEPOINT body"]

--| What ends a transaction whose body returned.
def Postgres.Connection.saving: List Postgres.Query := [Postgres.Query.plain "COMMIT"]

--| What ends a transaction whose body refused: its writes go back to the
--| savepoint, and its reads are committed, since what it read counts only
--| once that commit succeeds.
def Postgres.Connection.declining: List Postgres.Query :=
  [Postgres.Query.plain "ROLLBACK TO SAVEPOINT body", Postgres.Query.plain "COMMIT"]

--| How the statements that end a transaction were answered.
type Postgres.Closing =
  | Committed -- `COMMIT` was answered `COMMIT`
  | Again -- a conflict: nothing was saved, and the transaction may run again from its beginning
  | Unsaved (why: Postgres.Failure) -- nothing was saved, and running it again is no cure
  | Unanswered (why: Postgres.Lost) -- the connection was lost before the answer: if a `COMMIT` of writes was sent, nobody knows whether they were saved

--| Sends the statements that end a transaction
--| ([`Postgres.Connection.saving`] or [`Postgres.Connection.declining`])
--| and says how it ended.
--| Unless it is `Committed` or `Unanswered`, the connection comes back
--| rolled back and idle.
def Postgres.Connection.closing (connection: Postgres.Connection) (queries: List Postgres.Query):
    {Net, Clock} (Postgres.Closing, Postgres.Connection) :=
  match connection.exchange queries with
    | (Ok answers, after) =>
      if (answers.last.map (.tag)) == Some "COMMIT" then (Committed, after)
      else (Unsaved (OutOfTurn "the server rolled the transaction back"), after.rolledBack)
    | (Err (Lost why), after) => (Unanswered why, after)
    | (Err failure, after) =>
      if failure.isConflict then (Again, after.rolledBack) else (Unsaved failure, after.rolledBack)

--| `body` as one transaction, with `left` tries left of `tries`.
--| `doubts` counts the runs that a constraint refused
--| ([`Postgres.Connection.worthAnother`]).
def Postgres.Connection.rerunning (connection: Postgres.Connection)
    (tries doubts: Nat) (body: () → {Postgres.Asking, Throw r} a):
    (left: Nat) → {Net, Clock} (Postgres.Ended r a, Postgres.Connection)
  | Zero => (NotSaved (Conflicts tries), connection)
  | Succ left =>
    let ran := connection.attempt body
    let refused := (failure: Postgres.Failure) (link: Postgres.Connection) =>
      match failure.verdict with
        | Conflict => link.rerunning tries doubts body left
        | Clash if Postgres.Connection.worthAnother doubts left => link.rerunning tries (doubts + 1) body left
        | _ => (NotSaved failure, link)
    let ending :=
      (queries: List Postgres.Query) (saved: Postgres.Ended r a) (lost: Postgres.Lost → Postgres.Ended r a) =>
        match ran.connection.closing queries with
          | (Committed, after) => (saved, after)
          | (Again, after) => after.rerunning tries doubts body left
          -- It may be a constraint checked only at `COMMIT`.
          | (Unsaved why, after) => refused why after
          | (Unanswered why, after) => (lost why, after)
    match ran.attempt with
      | Returned value =>
        if ran.begun then ending Postgres.Connection.saving (Saved value) (why => NobodyKnows why)
        else (Saved value, ran.connection)
      | Refusing refusal =>
        if ran.begun then ending Postgres.Connection.declining (Declined refusal) (why => NotSaved (Lost why))
        else (Declined refusal, ran.connection)
      | Stopped failure => refused failure ran.connection.rolledBack

--| Runs `body` as one serializable transaction, and runs it again from
--| its beginning, up to `tries` times in all, when the server takes it
--| back for a conflict with another transaction (SQLSTATE 40001, or a
--| deadlock, 40P01), at a statement or at `COMMIT`. A unique or an
--| exclusion constraint's error may be such a conflict too, and is run
--| again twice at most (below).
--|
--|   import Std (Clock, Net, Postgres, Throw)
--|   import Std.Postgres.Ended (Saved, Declined, NotSaved, NobodyKnows)
--|
--|   def lastSeat (who: Text) (): {Postgres.Asking, Throw Text} Nat :=
--|     let taken := (Postgres.Asking.ask { text = "select who from seats" }).rows.length
--|     if 1 ≤ taken then Throw.throw "no seats left"
--|     let _ := Postgres.Asking.ask { text = "insert into seats (who) values ($1)", values = [Some who] }
--|     taken + 1
--|
--|   def book (connection: Postgres.Connection): {Net, Clock} Text :=
--|     match (connection.transaction (tries := 3) (lastSeat "ada")).fst with
--|       | Saved seat => "seat ${seat}"
--|       | Declined why => why
--|       | NotSaved why => "not booked: ${why.describe}"
--|       | NobodyKnows _ => "nobody knows whether the seat was booked"
--|
--| The body is a function of what it may do: ask the database
--| ([`Postgres.Asking`]) and refuse with a value of its own (`Throw r`),
--| and nothing else, so nothing it does outside the database can happen
--| twice. What comes back is from the one run that was committed:
--|
--| - `Saved value`: `COMMIT` was answered `COMMIT`. A value from a run
--|   that was taken back is never seen.
--| - `Declined refusal`: the body threw. Its writes were taken back to a
--|   savepoint and its reads committed, since what it read counts only
--|   once that commit succeeds; a conflict there runs it again, and it
--|   may then not refuse.
--| - `NotSaved why`: nothing was saved. A statement the server refused for
--|   a reason that isn't above ends the transaction so (the body is not
--|   resumed, and it is not run again), as do `tries` conflicts in a row,
--|   and a connection lost before `COMMIT` was sent, which is then closed.
--| - `NobodyKnows why`: the connection was lost after `COMMIT` was sent and
--|   before its answer. It may have been saved or not; it is never run
--|   again.
--|
--| With nobody else about it costs one write more than its statements:
--| `BEGIN` travels with the first, and `COMMIT` is the last. A conflict
--| can be a false one, between transactions that touch different rows,
--| and on small tables often is: don't tune `tries` on a test's tables.
--|
--| A unique value already taken is asked for, not caught: `insert … on
--| conflict do nothing returning …` gives no row back. A 23505 (or an
--| exclusion constraint's 23P01) arrives anyway when an update or a plain
--| insert meets a row that another transaction saved without looking
--| first, even if this one looked and saw none. The next run sees that
--| row, so the body runs again, and can refuse. If the row was there all
--| along, or the body doesn't look, each run is refused, and PostgreSQL
--| doesn't say which it was; so three runs in all may end so, whatever
--| `tries` says, and the last is `NotSaved` with the constraint's name.
--|
--| A run again follows at once, with no wait between. ([`Sql.overPostgres`]
--| waits a little from the third conflict on, for which it draws random
--| bytes; this row has no `Entropy`.)
--|
--| A transaction inside another is [`Postgres.inner`]. The connection
--| must be idle: with a transaction open on it (by a `BEGIN` sent by
--| hand) the answer is `NotSaved (OutOfTurn …)`.
-- docs/reviews/serializable-rerun.md, rules 1 to 9, and docs/reviews/SW-8333.
def Postgres.Connection.transaction (connection: Postgres.Connection)
    (tries: Nat) (body: () → {Postgres.Asking, Throw r} a):
    {Net, Clock} (Postgres.Ended r a, Postgres.Connection) :=
  if ¬connection.isOpen then (NotSaved Closed, connection)
  else if connection.status != Idle then (NotSaved (OutOfTurn "the connection is already in a transaction"), connection)
  else
    match connection.look 10 with
      | (Err failure, after) => (NotSaved failure, after)
      | (Ok _, after) => after.rerunning tries 0 body tries

--| A transaction inside a transaction's body: it joins the outer one as
--| a savepoint. Its value is `Ok`; a refusal it throws takes back its own
--| writes and is `Err`, for the outer body to go on from. A conflict
--| inside it runs the outermost body again from its beginning: after one,
--| the server accepts nothing more in that transaction.
def Postgres.inner (body: () → {Postgres.Asking, Throw r} a): {Postgres.Asking} Result a r :=
  let _ := Postgres.Asking.ask (Postgres.Query.plain "SAVEPOINT inner")
  match Throw.toResult body with
    | Ok value =>
      let _ := Postgres.Asking.ask (Postgres.Query.plain "RELEASE SAVEPOINT inner")
      Ok value
    | Err refusal =>
      let _ := Postgres.Asking.ask (Postgres.Query.plain "ROLLBACK TO SAVEPOINT inner")
      let _ := Postgres.Asking.ask (Postgres.Query.plain "RELEASE SAVEPOINT inner")
      Err refusal
