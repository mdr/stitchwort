import Postgres.Frontend (Password, SaslInitial, SaslResponse, Bind, Describe, Execute, Sync)
import Postgres.Auth (Accepted, Cleartext, Sasl, SaslContinue, SaslFinal, Unsupported)
import Postgres.Backend (
  Authentication,
  ParameterStatus,
  BackendKeyData,
  ParseComplete,
  BindComplete,
  NoData,
  RowDescription,
  DataRow,
  CommandComplete,
  EmptyQuery,
  ErrorResponse,
  NoticeResponse,
  Notification,
  ReadyForQuery
)
import Postgres.Outcome (Answered, Failed, OutOfStep)
import Postgres.Exchange.Phase (Parsing, Binding, Describing, Receiving, Completed, Refusing, Done)
import Postgres.SignIn.Step (Listen, Reply, SignedIn, Rejected, NoPassword, UnknownMethod, Abandoned, Astray)
import Postgres.SignIn.Stage (Unasked, Begun, Proving, ServerProved)
import Postgres.Scram.Refusal (NotOffered, AskedInClear, NotAsked, ServerUnproven)

--| One exchange with a PostgreSQL server, as a state machine over its
--| messages: what is sent for a statement, and what the server's answers
--| come to. It performs nothing; [`Postgres.Wire`](Postgres.Reader) turns
--| bytes into the messages it hears.
--|
--|   import Std (Postgres)
--|   import Std.Postgres.Backend (ParseComplete, BindComplete, NoData, CommandComplete, ReadyForQuery)
--|   import Std.Postgres.Outcome (Answered)
--|   import Std.Postgres.Status (Idle)
--|
--|   test "an update that changed two rows" :=
--|     let heard := [ParseComplete, BindComplete, NoData, CommandComplete "UPDATE 2", ReadyForQuery Idle]
--|     match Postgres.Exchange.run (statements := 1) heard with
--|       | Some (Answered [answer] Idle) => answer.changed == Some 2
--|       | _ => False
--|
--| An exchange is one write: each statement as Parse, Bind, Describe and
--| Execute, then one Sync ([`Postgres.Exchange.write`]). The server
--| answers each statement in turn and then ReadyForQuery, or stops at the
--| first error, skips the rest of the write and sends ReadyForQuery. So
--| the exchange always ends at ReadyForQuery, with every statement's
--| answer or with the first error, and the transaction status the next
--| write starts from ([`Postgres.Exchange.readyAgain`],
--| [`Postgres.Exchange.readySettles`]).
--|
--| **Nothing is an answer until ReadyForQuery.** Outside a transaction
--| the server saves at Sync, after it has sent CommandComplete, so an
--| error can follow a completed statement (a constraint checked at the
--| end does this). An [`Postgres.Outcome`] exists only once ReadyForQuery
--| has come.
--|
--| A message out of its place ends the exchange as
--| [`OutOfStep`](Postgres.Outcome): a value, which says what kind of
--| message came and when, and none of its content. The connection is
--| then to be closed.
-- docs/proposals/postgres.md §3; the order of the answers is
-- postgresql.org/docs/current/protocol-flow.html, "Extended Query".

--| What one statement gave: its columns (none for a statement that gives
--| no rows), its rows with each value as text or `None` for null, and the
--| server's tag, such as `SELECT 2` or `INSERT 0 1` (empty for an empty
--| statement).
type Postgres.Answer = {
  columns: List Postgres.Column,
  rows: List (List (Option Text)),
  tag: Text
}

--| How many rows the statement changed: the count an `INSERT`, `UPDATE`,
--| `DELETE` or `MERGE` tag ends with. `None` for any other statement (a
--| `SELECT`'s count is of rows given, not changed).
def Postgres.Answer.changed (answer: Postgres.Answer): Option Nat :=
  let words := answer.tag.utf8.split " ".utf8
  words.head.flatMap (verb =>
    if verb ∈ ["INSERT".utf8, "UPDATE".utf8, "DELETE".utf8, "MERGE".utf8] ∧ 2 ≤ words.length then
      words.last.flatMap (.toNatDecimal (maxDigits := 19))
    else None)

--| How an exchange ended.
type Postgres.Outcome =
  | Answered (answers: List Postgres.Answer) (status: Postgres.Status) -- one answer a statement, in order
  | Failed (error: Postgres.Error) (status: Postgres.Status) -- the server refused; the connection is in step
  | OutOfStep (why: Text) -- the server broke the protocol's order: close the connection

--| The name of a message's kind, for saying what came out of its place.
def Postgres.Backend.kind: Postgres.Backend → Text
  | Authentication _ => "Authentication"
  | ParameterStatus _ _ => "ParameterStatus"
  | BackendKeyData _ _ => "BackendKeyData"
  | ParseComplete => "ParseComplete"
  | BindComplete => "BindComplete"
  | NoData => "NoData"
  | RowDescription _ => "RowDescription"
  | DataRow _ => "DataRow"
  | CommandComplete _ => "CommandComplete"
  | EmptyQuery => "EmptyQueryResponse"
  | ErrorResponse _ => "ErrorResponse"
  | NoticeResponse _ => "NoticeResponse"
  | Notification => "NotificationResponse"
  | ReadyForQuery _ => "ReadyForQuery"

--| What the exchange waits for.
type Postgres.Exchange.Phase =
  | Parsing -- ParseComplete
  | Binding -- BindComplete
  | Describing -- RowDescription or NoData
  | Receiving -- rows, then CommandComplete
  | Completed -- every statement is answered: ReadyForQuery
  | Refusing (error: Postgres.Error) -- the server refused: ReadyForQuery, whatever comes before it
  | Done (outcome: Postgres.Outcome)

--| What the phase waits for, in words.
def Postgres.Exchange.Phase.awaited: Postgres.Exchange.Phase → Text
  | Parsing => "ParseComplete"
  | Binding => "BindComplete"
  | Describing => "RowDescription or NoData"
  | Receiving => "a row or CommandComplete"
  | Completed => "ReadyForQuery"
  | Refusing _ => "ReadyForQuery"
  | Done _ => "nothing"

--| What has been heard since the write.
type Postgres.Exchange = {
  phase: Postgres.Exchange.Phase,
  later: Nat, -- statements after the one being answered
  columns: List Postgres.Column,
  rows: List (List (Option Text)), -- newest first
  room: Nat, -- the bytes of rows the exchange still accepts
  answers: List Postgres.Answer, -- newest first
  notices: List Text -- the codes of the notices heard, newest first; the first hundred
}

--| What a row takes of an exchange's room: its values' bytes, and a
--| little for each value and for the row, so that empty rows aren't free.
def Postgres.Exchange.weight (values: List (Option Bytes)): Nat :=
  values.foldLeft 16 (sofar value => sofar + 8 + (value.map (.length)).getOr 0)

--| An exchange that has just written `statements` statements and a Sync.
--| It accepts rows of `maxBytes` in all (256 MiB unless said), and is out
--| of step at the row that passes it: a server can't make its client
--| hold rows without end.
def Postgres.Exchange.start (statements: Nat) (maxBytes: Nat := 268435456): Postgres.Exchange := {
  phase = if statements == 0 then Completed else Parsing,
  later = statements - 1,
  columns = [],
  rows = [],
  room = maxBytes,
  answers = [],
  notices = []
}

--| The messages for one statement: its text with `$1`, `$2`, … where its
--| values go, and the values apart, each as text or `None` for null. The
--| values never become part of the statement's text.
def Postgres.Exchange.statement (sql: Text) (values: List (Option Text)): List Postgres.Frontend :=
  [Postgres.Frontend.Parse sql, Bind (values.map (.map (.utf8))), Describe, Execute]

--| The bytes of one write: each statement, then one Sync. `None` if a
--| statement can't be sent ([`Postgres.Frontend.toBytes`]): its text
--| holds a zero byte, or it has over 65,535 values.
def Postgres.Exchange.write (statements: List (Text, List (Option Text))): Option Bytes :=
  let messages := statements.flatMap ((sql, values) => Postgres.Exchange.statement sql values) ++ [Sync]
  (messages.map (.toBytes)).allSome.map Bytes.concat

--| The exchange ended as out of step: `message` came while `phase`'s was
--| awaited.
def Postgres.Exchange.astray (exchange: Postgres.Exchange) (message: Postgres.Backend): Postgres.Exchange :=
  { exchange | phase = Done (OutOfStep "${message.kind} came while waiting for ${exchange.phase.awaited}") }

--| The exchange ended as out of step, for a reason about a row.
def Postgres.Exchange.badRow (exchange: Postgres.Exchange) (why: Text): Postgres.Exchange :=
  { exchange | phase = Done (OutOfStep why) }

--| The exchange with the statement being answered finished under `tag`.
def Postgres.Exchange.complete (exchange: Postgres.Exchange) (tag: Text): Postgres.Exchange := { exchange |
  phase = if exchange.later == 0 then Completed else Parsing,
  later = exchange.later - 1,
  answers = [{ columns = exchange.columns, rows = exchange.rows.reverse, tag }, ..exchange.answers],
  columns = [],
  rows = []
}

--| A value as text, a null staying null; `None` for bytes that aren't
--| UTF-8.
def Postgres.Exchange.text: (value: Option Bytes) → Option (Option Text)
  | None => Some None
  | Some bytes => bytes.toText.map Some

--| The exchange after a message that must come in its place: anything
--| but an error, a notice, a setting or a notification.
def Postgres.Exchange.step (exchange: Postgres.Exchange) (message: Postgres.Backend): Postgres.Exchange :=
  match exchange.phase, message with
    | Parsing, ParseComplete => { exchange | phase = Binding }
    | Binding, BindComplete => { exchange | phase = Describing }
    | Describing, RowDescription columns => { exchange | phase = Receiving, columns, rows = [] }
    | Describing, NoData => { exchange | phase = Receiving, columns = [], rows = [] }
    | Receiving, DataRow values =>
      if values.length ≠ exchange.columns.length then exchange.badRow "a row came with the wrong number of values"
      else if exchange.room < Postgres.Exchange.weight values then
        exchange.badRow "more rows came than the exchange accepts"
      else
        match (values.map Postgres.Exchange.text).allSome with
          | None => exchange.badRow "a row came with a value that isn't UTF-8"
          | Some row =>
            { exchange | rows = [row, ..exchange.rows], room = exchange.room - Postgres.Exchange.weight values }
    | Receiving, CommandComplete tag => exchange.complete tag
    | Receiving, EmptyQuery => exchange.complete ""
    | Completed, ReadyForQuery status => { exchange | phase = Done (Answered exchange.answers.reverse status) }
    | _, _ => exchange.astray message

--| The exchange after the server's next message. Once it has ended, no
--| message changes it. After an error only ReadyForQuery matters: the
--| server skips the rest of the write, and whatever it sends meanwhile is
--| passed over. A notice (kept by its code, up to a hundred of them), a
--| setting's new value and a notification can come between any two
--| messages and change nothing else.
def Postgres.Exchange.hear (exchange: Postgres.Exchange) (message: Postgres.Backend): Postgres.Exchange :=
  match exchange.phase with
    | Done _ => exchange
    | Refusing error =>
      match message with
        | ReadyForQuery status => { exchange | phase = Done (Failed error status) }
        | _ => exchange
    | _ =>
      match message with
        | NoticeResponse notice =>
          if exchange.notices.length < 100 then { exchange | notices = [notice.code, ..exchange.notices] } else exchange
        | ParameterStatus _ _ => exchange
        | Notification => exchange
        | ErrorResponse error => { exchange | phase = Refusing error }
        | _ => exchange.step message

--| The exchange after each of `messages` in turn.
def Postgres.Exchange.hearAll (exchange: Postgres.Exchange) (messages: List Postgres.Backend): Postgres.Exchange :=
  messages.foldLeft exchange Postgres.Exchange.hear

--| How the exchange ended, or `None` while ReadyForQuery hasn't come.
def Postgres.Exchange.outcome (exchange: Postgres.Exchange): Option Postgres.Outcome := match exchange.phase with
  | Done outcome => Some outcome
  | _ => None

--| What `messages` come to as the server's whole answer to a write of
--| `statements` statements, or `None` if they stop short of
--| ReadyForQuery.
def Postgres.Exchange.run (statements: Nat) (messages: List Postgres.Backend): Option Postgres.Outcome :=
  (Postgres.Exchange.start statements).hearAll messages |> .outcome

-- The laws

--| An exchange that has ended stays as it is.
theorem Postgres.Exchange.doneStays ∀ (messages: List Postgres.Backend)
    (exchange: Postgres.Exchange) (outcome: Postgres.Outcome)
    (done: exchange.phase = Done outcome):
    exchange.hearAll messages = exchange :=
  match messages with
    | [] => byComputing
    | [message, ..rest] =>
      let same: exchange.hear message = exchange := rewrite done
      rewrite same then Postgres.Exchange.doneStays rest exchange outcome done

--| Whether none of `messages` is ReadyForQuery.
def Postgres.Exchange.noneReady: (messages: List Postgres.Backend) → Bool
  | [] => True
  | [ReadyForQuery _, .._] => False
  | [_, ..rest] => Postgres.Exchange.noneReady rest

--| Once the server has refused, nothing it sends before ReadyForQuery
--| changes what it refused, and ReadyForQuery ends the exchange with
--| that error and the server's status.
theorem Postgres.Exchange.refusalStays ∀ (between: List Postgres.Backend) (exchange: Postgres.Exchange)
    (error: Postgres.Error) (status: Postgres.Status)
    (refusing: exchange.phase = Refusing error)
    (quiet: Postgres.Exchange.noneReady between = True):
    (exchange.hearAll (between ++ [ReadyForQuery status])).outcome = Some (Failed error status) :=
  match between, quiet with
    | [], _ => rewrite refusing
    | [message, ..rest], quiet =>
      match message, quiet with
        | ReadyForQuery early, quiet => Void.impossible (Bool.falseNotTrue quiet)
        | _, quiet =>
          let same: exchange.hear message = exchange := rewrite refusing
          rewrite same then Postgres.Exchange.refusalStays rest exchange error status refusing quiet

--| However far an exchange has got, an error ends it at the next
--| ReadyForQuery, as that error with the server's status: the client is
--| back in step, whatever was skipped between. `between` is what the
--| server sends from the error to ReadyForQuery.
theorem Postgres.Exchange.readyAgain ∀ (between: List Postgres.Backend) (exchange: Postgres.Exchange)
    (error: Postgres.Error) (status: Postgres.Status)
    (open: exchange.outcome = None)
    (calm: ∀ (earlier: Postgres.Error) => exchange.phase ≠ Refusing earlier)
    (quiet: Postgres.Exchange.noneReady between = True):
    (exchange.hearAll [ErrorResponse error, ..between ++ [ReadyForQuery status]]).outcome
      = Some (Failed error status) :=
  let refused := exchange.hear (ErrorResponse error)
  let refusing: refused.phase = Refusing error := match phase: exchange.phase, open with
    | Parsing, _ => cases
    | Binding, _ => cases
    | Describing, _ => cases
    | Receiving, _ => cases
    | Completed, _ => cases
    | Refusing earlier, _ => Void.impossible (calm earlier phase)
    | Done _, open => cases
  Postgres.Exchange.refusalStays between refused error status refusing quiet

--| Whatever state an exchange is in, ReadyForQuery ends it: it never
--| waits past the message that ends the server's answer.
theorem Postgres.Exchange.readySettles ∀ (exchange: Postgres.Exchange) (status: Postgres.Status):
    (exchange.hear (ReadyForQuery status)).outcome.isSome = True :=
  match phase: exchange.phase with
    | Parsing => cases
    | Binding => cases
    | Describing => cases
    | Receiving => cases
    | Completed => cases
    | Refusing _ => cases
    | Done _ => cases

-- Signing in

--| What the server said by the time it was ready: its settings (such as
--| `server_version`), the process and key a cancel request would quote,
--| and the transaction status, which is idle.
type Postgres.Session = {
  settings: List (Text, Text),
  process: Nat,
  key: Bytes,
  status: Postgres.Status
}

--| What to do after a message at the start of a connection.
type Postgres.SignIn.Step =
  | Listen -- nothing yet
  | Reply (message: Postgres.Frontend) -- send this, and listen
  | SignedIn (session: Postgres.Session) -- the connection is ready for an exchange
  | Rejected (error: Postgres.Error) -- the server refused, and closes the connection
  | NoPassword -- the server asks for a password and none was given
  | UnknownMethod (method: Text) -- the server asks for a sign-in this client can't do
  | Abandoned (why: Postgres.Scram.Refusal) -- this client gave up: the password or the server couldn't be trusted to the exchange
  | Astray (why: Text) -- the server broke the protocol's order

--| How far SCRAM has got ([`Postgres.Scram`]).
type Postgres.SignIn.Stage =
  | Unasked -- the server hasn't asked for it
  | Begun (started: Postgres.Scram.Started) -- our first message is sent
  | Proving (proved: Postgres.Scram.Proved) -- our proof is sent, and the server owes its own
  | ServerProved -- the server's signature was right

--| Where signing in has got to. The last five steps are final: the
--| connection is to be closed, and every later message gets the same step.
type Postgres.SignIn = {
  password: Option Secret,
  clear: Bool, -- whether the password may be sent as it is
  nonce: Option Postgres.Scram.Nonce, -- for SCRAM, which can't be spoken without one
  leastRounds: Nat, -- the fewest iterations a server may name for SCRAM
  mostRounds: Nat, -- the most
  stage: Postgres.SignIn.Stage,
  replied: Bool,
  accepted: Bool,
  settings: List (Text, Text), -- newest first
  key: Option (Nat, Bytes),
  ended: Option Postgres.SignIn.Step
}

--| Signing in just after the start-up message
--| ([`Postgres.Frontend.startup`]) was sent. With a password, it is sent
--| as it is if the server asks for one in cleartext; with `None`, none is
--| ever sent. The server chooses the method, so give a password only on a
--| connection that may carry it. This one can't speak SCRAM
--| ([`Postgres.SignIn.proving`] can).
def Postgres.SignIn.start (password: Option Secret): Postgres.SignIn := {
  password,
  clear = True,
  nonce = None,
  leastRounds = 0,
  mostRounds = 0,
  stage = Unasked,
  replied = False,
  accepted = False,
  settings = [],
  key = None,
  ended = None
}

--| Signing in with a password by SCRAM-SHA-256, with `nonce` fresh for
--| this sign-in, refusing a server that names fewer than `leastRounds` or more than `mostRounds`
--| iterations. The server must prove it knows the password before it is
--| believed: one that lets us in without asking is refused. With `clear`,
--| the password is also sent as it is to a server that asks for that, and
--| a server that asks for nothing is believed, as
--| [`Postgres.SignIn.start`] has it.
def Postgres.SignIn.proving (password: Secret) (clear: Bool)
    (nonce: Postgres.Scram.Nonce) (leastRounds mostRounds: Nat):
    Postgres.SignIn :=
  { Postgres.SignIn.start (Some password) | clear, nonce = Some nonce, leastRounds, mostRounds }

--| Whether the server may now be believed when it says the sign-in is
--| accepted: it has proved itself by SCRAM, or it was never asked to and
--| the settings don't demand it.
def Postgres.SignIn.mayAccept (signIn: Postgres.SignIn): Bool := match signIn.stage with
  | ServerProved => True
  | Unasked => signIn.clear ∨ signIn.password.isNone
  | _ => False

--| Signing in, ended with `step`.
def Postgres.SignIn.end (signIn: Postgres.SignIn) (step: Postgres.SignIn.Step):
    (Postgres.SignIn.Step, Postgres.SignIn) :=
  (step, { signIn | ended = Some step })

--| What to do after the server's next message, and where signing in is
--| then. Trust, a cleartext password and SCRAM-SHA-256 are the methods
--| spoken. "Accepted" is believed only when [`Postgres.SignIn.mayAccept`]
--| says so: after SCRAM has begun, only once the server's signature was
--| right.
def Postgres.SignIn.hear (signIn: Postgres.SignIn) (message: Postgres.Backend):
    (Postgres.SignIn.Step, Postgres.SignIn) :=
  match signIn.ended with
    | Some step => (step, signIn)
    | None =>
      let astray := signIn.end (Astray "${message.kind} came while signing in")
      match message with
        | NoticeResponse _ => (Listen, signIn)
        | ErrorResponse error => signIn.end (Rejected error)
        | Authentication request =>
          if signIn.accepted then astray
          else
            match request with
              | Accepted =>
                if signIn.mayAccept then (Listen, { signIn | accepted = True })
                else
                  signIn.end
                    (Abandoned
                      (match signIn.stage with
                        | Unasked => NotAsked
                        | _ => ServerUnproven))
              | Cleartext =>
                match signIn.password with
                  | None => signIn.end NoPassword
                  | Some password =>
                    if signIn.replied then astray
                    else if ¬signIn.clear then signIn.end (Abandoned AskedInClear)
                    else (Reply (Password password), { signIn | replied = True })
              | Sasl mechanisms =>
                match (signIn.password, signIn.nonce) with
                  | (None, _) => signIn.end NoPassword
                  | (Some _, None) => signIn.end (UnknownMethod "SASL (${Text.joinWith mechanisms ", "})")
                  | (Some _, Some nonce) =>
                    if signIn.replied then astray
                    else if ¬("SCRAM-SHA-256" ∈ mechanisms) then signIn.end (Abandoned (NotOffered mechanisms))
                    else
                      let (first, started) := Postgres.Scram.start nonce
                      (Reply (SaslInitial "SCRAM-SHA-256" first), { signIn | replied = True, stage = Begun started })
              | SaslContinue data =>
                match (signIn.stage, signIn.password) with
                  | (Begun started, Some password) =>
                    let proof :=
                      (Postgres.Scram.readServerFirst started signIn.leastRounds signIn.mostRounds data).flatMap
                        (challenge => Postgres.Scram.prove challenge password)
                    match proof with
                      | Err why => signIn.end (Abandoned why)
                      | Ok (final, proved) => (Reply (SaslResponse final), { signIn | stage = Proving proved })
                  | _ => astray
              | SaslFinal data =>
                match signIn.stage with
                  | Proving proved =>
                    match Postgres.Scram.checkServerFinal proved data with
                      | Err why => signIn.end (Abandoned why)
                      | Ok _ => (Listen, { signIn | stage = ServerProved })
                  | _ => astray
              | Unsupported method => signIn.end (UnknownMethod "method ${method}")
        | ParameterStatus name value =>
          if ¬signIn.accepted ∨ 1000 ≤ signIn.settings.length then astray
          else (Listen, { signIn | settings = [(name, value), ..signIn.settings] })
        | BackendKeyData process key =>
          if signIn.accepted then (Listen, { signIn | key = Some (process, key) }) else astray
        | ReadyForQuery status =>
          if signIn.accepted then
            let (process, key) := signIn.key.getOr (0, Bytes.empty)
            signIn.end (SignedIn { settings = signIn.settings.reverse, process, key, status })
          else astray
        | _ => astray
