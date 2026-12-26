-- Does a serializable transaction that runs again on a conflict work as
-- promised (SW-7966, D4203)? Parts 1 to 4 are the client of
-- docs/reviews/postgres-session-probe/session.sw, unchanged but for two
-- things: `BEGIN` asks for Serializable, and the transaction that doesn't run
-- again is called `Sql.scope`. Part 5 is the transaction that does, and part
-- 6 the scenarios, against a real server with rival.py as the other
-- connection:
--
--   $ stitchwort run rerun.sw     (and `python3 rival.py 55432 PORT rerun-messages.txt`)
--
-- rerun.txt is what it printed, and rerun-messages.txt each write and answer.
import Std (
  Bool,
  Byte,
  Bytes,
  Clock,
  Described,
  Duration,
  Emit,
  Eq,
  Fail,
  Http,
  IO,
  Instant,
  Int,
  Json,
  List,
  Listener,
  Map,
  Nat,
  Net,
  Option,
  Result,
  Socket,
  State,
  Text,
  Throw,
  byDecision
)
import Std.Described.Data (DBool, DCase, DInt, DNat, DText)
import Std.Described.Shape (SBool, SInt, SNat, SOption, SRecord, SText)
import Std.Described.Step (AtEntry, AtItem, InField)
import Std.Http (ApiError, Hole, Request, Response, Route, Status)
import Std.Http.Method (Post)
import Sql.Request (Find, Insert, Update, Select, Written)
import Sql.Edge (Begin, Commit, Rest)
import Sql.Test (Is, AtLeast)
import Sql.Clash (Taken, Missing)
import Sql.Attempt (Returned, Declined, Failed, Conflict)

-- Part 1: the wire

--| `n` in `width` bytes, most significant first.
def bigEndian: (width: Nat) → (n: Nat) → List Nat
  | Zero, _ => []
  | Succ fewer, n => bigEndian fewer (n / 256) ++ [n % 256]

def number (width n: Nat): Bytes := Bytes.fromNats (bigEndian width n)

--| The number whose bytes these are, most significant first.
def toNumber (bytes: Bytes): Nat := bytes.foldLeft 0 (sofar byte => sofar * 256 + byte.value)

--| The protocol's String: the text's bytes, then a zero.
def cstring (text: Text): Bytes := text.utf8.append (Bytes.fromNats [0])

--| A message with its type byte and its length, which counts itself.
def framed (tag: Text) (body: List Bytes): Bytes :=
  let body := Bytes.concat body
  Bytes.concat [tag.utf8, number 4 (body.length + 4), body]

type Frontend =
  | Startup (settings: List (Text, Text))
  | Password (password: Text)
  | Parse (sql: Text)
  | Bind (values: List (Option Text))
  | Describe
  | Execute
  | Sync
  | Terminate

def parameter: Option Text → Bytes
  | None => number 4 4294967295
  | Some value => Bytes.concat [number 4 value.utf8.length, value.utf8]

--| A message as bytes: the unnamed statement and portal, every type left to
--| the server, every value as text.
def Frontend.encode: Frontend → Bytes
  | Startup settings =>
    let body :=
      Bytes.concat
        ([number 4 196608] ++ settings.flatMap ((name, value) => [cstring name, cstring value]) ++ [number 1 0])
    (number 4 (body.length + 4)).append body
  | Password password => framed "p" [cstring password]
  | Parse sql => framed "P" [cstring "", cstring sql, number 2 0]
  | Bind values =>
    framed "B" ([cstring "", cstring "", number 2 0, number 2 values.length] ++ values.map parameter ++ [number 2 0])
  | Describe => framed "D" ["P".utf8, cstring ""]
  | Execute => framed "E" [cstring "", number 4 0]
  | Sync => framed "S" []
  | Terminate => framed "X" []

type Block = | Idle | InBlock | FailedBlock

--| What the server said was wrong. `constraint` is the constraint's name as
--| the server has it, or empty.
type Sql.Error = { code: Text, constraint: Text, message: Text }

type Backend =
  | SignIn (method: Nat) -- 0 is "signed in"
  | Passed -- a step is done, or something to ignore: `1`, `2`, `n`, `S`, `K`, `A`
  | Columns (columns: List (Text, Nat)) -- each column's name and type number
  | DataRow (values: List (Option Bytes))
  | Complete (tag: Text)
  | Refused (error: Sql.Error)
  | Notice (notice: Sql.Error)
  | Ready (status: Block)

--| The bytes before the first zero, as text, and what follows it.
def cutString (bytes: Bytes): Option (Text, Bytes) :=
  let at <- bytes.find 0 (Bytes.fromNats [0])
  let text <- (bytes.take at).toText
  Some (text, bytes.drop (at + 1))

--| `count` values, each a length and its bytes, or -1 for null; and nothing after them.
def dataValues: (count: Nat) → (bytes: Bytes) → Option (List (Option Bytes))
  | Zero, bytes => if bytes.isEmpty then Some [] else None
  | Succ fewer, bytes =>
    let length := (toNumber (bytes.take 4))
    let after := bytes.drop 4
    if bytes.length < 4 then None
    else if length == 4294967295 then (dataValues fewer after).map (rest => [None, ..rest])
    else if after.length < length then None
    else (dataValues fewer (after.drop length)).map (rest => [Some (after.take length), ..rest])

--| `count` columns: a name, then 18 bytes of which the seventh to tenth are
--| the type's number.
def columnFacts: (count: Nat) → (bytes: Bytes) → Option (List (Text, Nat))
  | Zero, bytes => if bytes.isEmpty then Some [] else None
  | Succ fewer, bytes =>
    let (name, after) <- cutString bytes
    if after.length < 18 then None
    else (columnFacts fewer (after.drop 18)).map (rest => [(name, (toNumber (after.slice 6 10))), ..rest])

--| An error's fields: a code byte and a text each, ended by a zero.
def errorFields: (fuel: Nat) → (bytes: Bytes) → Option (List (Nat, Text))
  | Zero, _ => None
  | Succ fuel, bytes =>
    let (code, after) <- bytes.uncons
    if code.value == 0 then (if after.isEmpty then Some [] else None)
    else
      let (text, rest) <- cutString after
      let more <- errorFields fuel rest
      Some [(code.value, text), ..more]

def Sql.Error.ofFields (body: Bytes): Option Sql.Error := (errorFields (body.length + 1) body).map (fields =>
  let field := (code: Nat) => (fields.lookup code).getOr ""
  { code = field 67, constraint = field 110, message = field 77 })

--| A message from its type byte and body; `None` for a type this client
--| doesn't speak (COPY's among them) or a body that breaks its layout.
def Backend.decode (tag: Nat) (body: Bytes): Option Backend := match tag with
  | 82 => if body.length < 4 then None else Some (SignIn (toNumber (body.take 4)))
  | 49 | 50 | 110 | 83 | 75 | 65 => Some Passed
  | 84 => (columnFacts (toNumber (body.take 2)) (body.drop 2)).map Columns
  | 68 => (dataValues (toNumber (body.take 2)) (body.drop 2)).map DataRow
  | 67 => (cutString body).map (.fst >> Complete)
  | 73 => Some (Complete "") -- an empty statement ends so
  | 69 => (Sql.Error.ofFields body).map Refused
  | 78 => (Sql.Error.ofFields body).map Notice
  | 90 =>
    body.toNats
      |> match some
        | [73] => Ready Idle
        | [84] => Ready InBlock
        | [69] => Ready FailedBlock
  | _ => None

--| The most a message may hold. Only rows are long.
def longest (tag: Nat): Nat := if tag == 68 then 67108864 else 65536

type Cut =
  | Short -- wait for more
  | Message (message: Backend) (rest: Bytes)
  | Broken (why: Text) -- not the protocol, or no longer in step with it

def cutMessage (bytes: Bytes): Cut := match bytes.uncons with
  | None => Short
  | Some (tag, after) =>
    if ¬[82, 49, 50, 110, 83, 75, 65, 84, 68, 67, 73, 69, 78, 90].contains tag.value then
      Broken "a message of type ${tag.value}"
    else if after.length < 4 then Short
    else
      let length := (toNumber (after.take 4))
      if length < 4 ∨ longest tag.value < length then Broken "a message of ${length} bytes"
      else if after.length < length then Short
      else
        match Backend.decode tag.value (after.slice 4 length) with
          | None => Broken "a message of type ${tag.value} that breaks its layout"
          | Some message => Message message (after.drop length)

-- Part 2: one exchange

--| What one statement gave.
type Answer = {
  columns: List (Text, Nat),
  rows: List (List (Option Bytes)),
  tag: Text
}

--| What has been heard since the last thing sent. Nothing in it is an answer
--| until `ready`: the server commits at Sync, after CommandComplete, so an
--| error can still follow a completed statement.
type Talk = {
  columns: List (Text, Nat),
  rows: List (List (Option Bytes)), -- newest first
  answers: List Answer, -- newest first
  error: Option Sql.Error,
  notices: List Sql.Error, -- newest first
  signIn: Option Nat, -- what the server asks for, until it's answered
  ready: Option Block
}

def Talk.start: Talk :=
  { columns = [], rows = [], answers = [], error = None, notices = [], signIn = None, ready = None }

def Talk.hear (talk: Talk): (message: Backend) → Talk
  | SignIn method => { talk | signIn = if method == 0 then None else Some method }
  | Passed => talk
  | Columns columns => { talk | columns, rows = [] }
  | DataRow values => { talk | rows = [values, ..talk.rows] }
  | Complete tag => { talk |
    answers = [{ columns = talk.columns, rows = talk.rows.reverse, tag }, ..talk.answers],
    columns = [],
    rows = []
  }
  | Refused error =>
    match talk.error with
      | None => { talk | error = Some error }
      | Some _ => talk
  | Notice notice => { talk | notices = [notice, ..talk.notices] }
  | Ready status => { talk | ready = Some status }

def Talk.hearAll (talk: Talk) (messages: List Backend): Talk := messages.foldLeft talk Talk.hear

--| Once the server has refused, no message changes what it refused.
theorem Talk.errorStays ∀ (messages: List Backend) (talk: Talk) (error: Sql.Error)
    (refused: talk.error = Some error):
    (talk.hearAll messages).error = Some error :=
  match messages with
    | [] => refused
    | [message, ..rest] =>
      let kept: (talk.hear message).error = Some error := match message with
        | Refused _ => rewrite refused then refused
        | SignIn _ | Passed | Columns _ | DataRow _ | Complete _ | Notice _ | Ready _ => refused
      Talk.errorStays rest (talk.hear message) error kept

--| Whatever arrives between an error and ReadyForQuery, the exchange ends
--| there: the error is the one that came first, and the status is the
--| server's, on which the next statement is sent.
theorem Talk.readyAgain ∀ (between: List Backend) (talk: Talk) (error: Sql.Error) (status: Block)
    (well: talk.error = None):
    (talk.hearAll [Refused error, ..between ++ [Ready status]]).ready = Some status
      ∧ (talk.hearAll [Refused error, ..between ++ [Ready status]]).error = Some error :=
  let refused := talk.hear (Refused error)
  let first: refused.error = Some error := rewrite well
  let split := List.foldLeftAppend between refused [Ready status] Talk.hear
  Both (Eq.cong (.ready) split) (Eq.trans (Eq.cong (.error) split) (Talk.errorStays between refused error first))

type Heard =
  | More (talk: Talk) (left: Bytes)
  | Done (talk: Talk) (status: Block) (left: Bytes)
  | Nonsense (why: Text)

--| Hears every whole message in `bytes`, up to ReadyForQuery.
def Talk.read (talk: Talk) (bytes: Bytes): (fuel: Nat) → Heard
  | 0 => More talk bytes
  | Succ fuel =>
    match cutMessage bytes with
      | Short => More talk bytes
      | Broken why => Nonsense why
      | Message message rest =>
        let talk := talk.hear message
        match talk.ready with
          | Some status => Done talk status rest
          | None => Talk.read talk rest fuel

-- Part 3: a connection and its transactions, over a network

type Origin = { host: Text, port: Nat }

--| `Net`'s missing operation, as an ability of its own.
ability Dial where
  connect: (Origin, Duration) → {Dial} Result Socket Net.Error

type Settings = {
  to: Origin,
  user: Text,
  database: Text,
  password: Text := "",
  within: Duration := Duration.ofSeconds 5 -- the whole of one exchange
}

--| An open connection with no answer owed on it.
type Link = { socket: Socket, left: Bytes, status: Block }

--| Why an exchange never reached ReadyForQuery. The connection is closed.
type Lost = {
  why: Text,
  gone: Bool, -- the other end had closed or reset it, rather than being slow or odd
  error: Option Sql.Error -- what the server said first, if anything
}

def settingsSent (settings: Settings): List (Text, Text) := [
  ("user", settings.user),
  ("database", settings.database),
  ("client_encoding", "UTF8"),
  ("DateStyle", "ISO"),
  ("TimeZone", "UTC")
]

--| Hears until ReadyForQuery, or `deadline` in microseconds. `turns` bounds
--| the receives; each that goes on brings a byte.
def listen (settings: Settings) (socket: Socket) (deadline: Nat) (talk: Talk) (left: Bytes):
    (turns: Nat) → {Net, Clock} Result (Talk, Link) Lost
  | 0 => Err { why = "the answer is too long", gone = False, error = talk.error }
  | Succ turns =>
    let lost := (talk: Talk) (why: Text) (gone: Bool) => ({ why, gone, error = talk.error }: Lost)
    let receive := (talk: Talk) (left: Bytes) =>
      match Net.receive (socket, Duration.ofMicros (deadline - (Clock.elapsed ()).toMicros)) with
        | Ok (Net.Received.Arrived bytes) => listen settings socket deadline talk (left.append bytes) turns
        | Ok Net.Received.TimedOut => Err (lost talk "no whole answer in ${settings.within.toMillis} ms" False)
        | Ok Net.Received.Closed => Err (lost talk "the server hung up" True)
        | Err error => Err (lost talk (Http.Serve.why error) True)
    match talk.read left (left.length + 1) with
      | Nonsense why => Err (lost talk why False)
      | Done talk status left => Ok (talk, { socket, left, status })
      | More heard left =>
        match heard.signIn with
          | None => receive heard left
          | Some 3 =>
            match Net.send (socket, [(Password settings.password).encode], settings.within) with
              | Ok _ => receive { heard | signIn = None } left
              | Err error => Err (lost heard (Http.Serve.why error) True)
          | Some method => Err (lost heard "the server wants sign-in method ${method}" False)

--| Sends `messages` in one write and hears the server out. On `Err` the
--| connection is closed, so nothing is ever owed on one that is kept.
def Link.exchange (settings: Settings) (socket: Socket) (left: Bytes) (messages: List Frontend):
    {Net, Clock} Result (Talk, Link) Lost :=
  let deadline := (Clock.elapsed ()).toMicros + settings.within.toMicros
  let heard := match Net.send (socket, messages.map .encode, settings.within) with
    | Ok _ => listen settings socket deadline Talk.start left 1000000
    | Err error => Err ({ why = Http.Serve.why error, gone = True, error = None }: Lost)
  match heard with
    | Ok answer => Ok answer
    | Err lost =>
      Net.close socket
      Err lost

--| A new connection, signed in.
def Link.open (settings: Settings): {Dial, Net, Clock} Result Link Lost :=
  match Dial.connect (settings.to, settings.within) with
    | Err error => Err { why = "can't connect: ${Http.Serve.why error}", gone = True, error = None }
    | Ok socket =>
      match Link.exchange settings socket Bytes.empty [Startup (settingsSent settings)] with
        | Err lost => Err lost
        | Ok (talk, link) =>
          match talk.error with
            | None => Ok link
            | Some error => Err { why = "refused at the start", gone = False, error = Some error }

--| Whether an idle connection can still be used: the other end hasn't hung
--| up, and what it said meanwhile (a notice, a changed setting) is only that.
def Link.alive (link: Link): (looks: Nat) → {Net} Option Link
  | 0 => None
  | Succ looks =>
    match Net.receive (link.socket, Duration.ofMicros 0) with
      | Ok Net.Received.TimedOut => if link.left.isEmpty then Some link else None
      | Ok (Net.Received.Arrived bytes) =>
        let bytes := link.left.append bytes
        match Talk.start.read bytes (bytes.length + 1) with
          | More talk left => if talk.error.isSome then None else { link | left }.alive looks
          | _ => None
      | _ => None

--| One scope of a transaction, outermost `BEGIN`, the others savepoints.
type Scope = { name: Text, sent: Bool }

def Scope.opener (scope: Scope): Text :=
  if scope.name == "" then "BEGIN ISOLATION LEVEL SERIALIZABLE" else "SAVEPOINT ${scope.name}"

def Scope.undo (scope: Scope): Text := if scope.name == "" then "ROLLBACK" else "ROLLBACK TO SAVEPOINT ${scope.name}"

--| What the handler holds: the connection, the scopes open on it, innermost
--| first, and statements that can wait for the next write.
type Conn = {
  settings: Settings,
  link: Option Link,
  scopes: List Scope,
  waiting: List Text,
  notices: List Sql.Error
}

def Conn.none (settings: Settings): Conn := { settings, link = None, scopes = [], waiting = [], notices = [] }

--| Whether the server has a transaction open for these scopes, or had one
--| on a connection that is lost.
def Conn.begun (conn: Conn): Bool := conn.scopes.any .sent

def statement (sql: Text) (values: List (Option Text)): List Frontend := [Parse sql, Bind values, Describe, Execute]

def plain (sql: Text): List Frontend := statement sql []

--| Sends `texts`, none with values, as one write.
def Conn.command (conn: Conn) (link: Link) (texts: List Text): {Net, Clock} (Result Talk Lost, Conn) :=
  match Link.exchange conn.settings link.socket link.left (texts.flatMap plain ++ [Sync]) with
    | Err lost => (Err lost, { conn | link = None })
    | Ok (talk, link) => (Ok talk, { conn | link = Some link, notices = talk.notices ++ conn.notices })

--| The connection with only the outermost `depth` scopes open. A scope deeper
--| than that was dropped by its work, so what it did is taken back.
def Conn.settle (conn: Conn) (depth: Nat): {Net, Clock} Conn :=
  let dropped := conn.scopes.take (conn.scopes.length - depth)
  let kept := { conn | scopes = conn.scopes.drop (conn.scopes.length - depth) }
  match (dropped.filter .sent).last, conn.link with
    | Some scope, Some link => ({ kept | waiting = [] }.command link [scope.undo]).snd
    | _, _ => kept

def Lost.toError (lost: Lost) (code: Text): Sql.Error := match lost.error with
  | Some error => error
  | None => { code, constraint = "", message = lost.why }

--| What was sent may have been saved or not (`transaction_resolution_unknown`),
--| whatever the server said before the connection was lost.
def Lost.unknown (lost: Lost): Sql.Error := { code = "08007", constraint = "", message = lost.why }

--| Whether running it twice is the same as once.
def Sql.Request.harmless: Sql.Request → Bool := matches | Find _ _ _ | Select _ _

--| Runs one request in the open scopes. A connection found dead is replaced,
--| and the request sent again, only while nothing can have been saved by the
--| first sending: it reads, or its transaction was never committed.
def Conn.perform (conn: Conn) (request: Sql.Request):
    (again: Nat) → {Dial, Net, Clock} (Result (List Row) Sql.Error, Conn)
  | again =>
    let begun := conn.begun
    let ready := match conn.link with
      | Some link =>
        if begun then Ok link
        else
          (match link.alive 10 with
            | Some link => Ok link
            | None =>
              Net.close link.socket
              Link.open conn.settings)
      | None =>
        if begun then Err ({ why = "the connection was lost inside a transaction", gone = False, error = None }: Lost)
        else Link.open conn.settings
    match ready with
      | Err lost => (Err (lost.toError (if begun then "08006" else "08001")), { conn | link = None })
      | Ok link =>
        let guarded := ¬conn.scopes.isEmpty ∧ request.canClash
        let before :=
          conn.waiting
            ++ (conn.scopes.reverse.filter (scope => ¬scope.sent)).map .opener
            ++ (if guarded then ["SAVEPOINT clash"] else [])
        let after := if guarded then ["RELEASE SAVEPOINT clash"] else []
        let (sql, values) := request.statement
        let messages := before.flatMap plain ++ statement sql values ++ after.flatMap plain ++ [Sync]
        let opened := { conn | scopes = conn.scopes.map (scope => { scope | sent = True }), waiting = [] }
        match Link.exchange conn.settings link.socket link.left messages with
          | Err lost =>
            let safe := request.harmless ∨ ¬conn.scopes.isEmpty
            match again with
              | Succ fewer if ¬begun ∧ lost.gone ∧ lost.error.isNone ∧ safe =>
                { conn | link = None }.perform request fewer
              | _ =>
                let error := if safe then lost.toError "08006" else lost.unknown
                (Err error, { opened | link = None })
          | Ok (talk, link) =>
            let opened := { opened | link = Some link, notices = talk.notices ++ opened.notices }
            match talk.error with
              | Some error =>
                if guarded ∧ talk.answers.length == before.length then
                  (Err error, (opened.command link ["ROLLBACK TO SAVEPOINT clash", "RELEASE SAVEPOINT clash"]).snd)
                else (Err error, opened)
              | None =>
                match talk.answers.reverse.get before.length with
                  | None => (Err { code = "08P01", constraint = "", message = "an answer is missing" }, opened)
                  | Some answer => (answer.toRows, opened)

--| Ends the scope at `depth`. Only the outermost waits for the server: it is
--| saved when `COMMIT` is answered by `COMMIT`, and not before.
def Conn.commit (conn: Conn) (depth: Nat): {Net, Clock} (Result () Sql.Error, Conn) :=
  let conn := conn.settle (depth + 1)
  match conn.scopes with
    | [] => (Ok (), conn)
    | [scope, ..outer] =>
      let failed := (why: Text) => (Sql.refusal "25P02" "" why: Result () Sql.Error)
      let ended := { conn | scopes = outer }
      if ¬scope.sent then (Ok (), ended)
      else
        match conn.link with
          | None =>
            let lost: Sql.Error := { code = "08006", constraint = "", message = "the connection was lost" }
            (Err lost, ended)
          | Some link =>
            if link.status != InBlock then
              (failed "a statement in the transaction failed, so it was rolled back", conn.settle depth)
            else if depth > 0 then (Ok (), { ended | waiting = conn.waiting ++ ["RELEASE SAVEPOINT ${scope.name}"] })
            else
              match { ended | waiting = [] }.command link ["COMMIT"] with
                | (Err lost, after) => (Err lost.unknown, after)
                | (Ok talk, after) =>
                  match talk.error, talk.answers with
                    | Some error, _ => (Err error, after)
                    | None, [{ tag = "COMMIT", .. }, .._] => (Ok (), after)
                    | None, _ => (failed "the server rolled the transaction back", after)

--| Says what the server volunteered, once. Not a local helper of
--| `Sql.overNet`'s: that shuts out programs that may run for ever, a server
--| among them (local-helper-row.sw.txt).
def Conn.told (conn: Conn) (say: Text → {e} ()): {e} Conn :=
  if ¬conn.notices.isEmpty then say "postgres said: ${Text.joinWith (conn.notices.reverse.map .code) ", "}"
  { conn | notices = [] }

--| `Sql` over one connection, on the network its program may use too. The
--| connection is opened by the first statement, and kept.
def Sql.overNet (settings: Settings) (say: Text → {Dial, Net, Clock | e} ()) (prog: () → {Sql, Dial, Net, Clock | e} a):
    {Dial, Net, Clock | e} a :=
  let run: Conn → {Dial, Net, Clock | e} a :=
    handle prog() with
      | return result => conn =>
        match (conn.settle 0).link with
          | Some link =>
            let _ := Net.send (link.socket, [Terminate.encode], settings.within)
            Net.close link.socket
          | None => ()
        result
      | Sql.ask request, resume => conn =>
        let (answer, after) := (conn.settle 0).perform request 1
        resume answer (after.told say)
      | Sql.within asked, resume => conn =>
        let (depth, request) := asked
        let (answer, after) := (conn.settle depth).perform request 1
        resume answer (after.told say)
      | Sql.step asked, resume => conn =>
        let (depth, edge) := asked
        match edge with
          | Begin =>
            let conn := conn.settle depth
            let name := if depth == 0 then "" else "s${depth}"
            resume (Ok ()) { conn | scopes = [{ name, sent = False }, ..conn.scopes] }
          | Commit =>
            let (answer, after) := conn.commit depth
            resume answer (after.told say)
          | Rest => resume (Ok ()) (if depth == 0 then conn.settle 0 else conn)
  run (Conn.none settings)

-- Part 4: the typed layer

--| One value in a row, as a database holds it.
type Cell =
  | Null
  | Whole (number: Int)
  | Words (text: Text)
  | Flag (bool: Bool)

--| A row: each column's name and its cell.
type Row = List (Text, Cell)

type Kind = | WholeKind | WordsKind | FlagKind

--| One column, as a schema states it.
type ColumnFact = { name: Text, kind: Kind, nullable: Bool }

--| One table, as a schema states it: what `stitchwort sql schema` would
--| write from the migrations (typed-database.md §3).
type TableFact = {
  name: Text,
  columns: List ColumnFact,
  unique: List Text,
  references: List (Text, Text)
}

def Kind.name: Kind → Text
  | WholeKind => "a whole number"
  | WordsKind => "text"
  | FlagKind => "a boolean"

def Cell.describe: Cell → Text
  | Null => "null"
  | Whole _ => "a whole number"
  | Words _ => "text"
  | Flag _ => "a boolean"

--| The kind of column a field's shape is stored in: a number, text or a
--| boolean, or a record of one such field (a new type, or a value with a
--| proof beside it).
def Kind.of: (shape: Described.Shape) → Option Kind
  | SNat _ => Some WholeKind
  | SInt _ => Some WholeKind
  | SText => Some WordsKind
  | SBool => Some FlagKind
  | SRecord _ [{ name = _, shape, default = _ }] => Kind.of shape
  | _ => None

def ColumnFact.of (name: Text): (shape: Described.Shape) → Option ColumnFact
  | SOption item => (Kind.of item).map (kind => { name, kind, nullable = True })
  | shape => (Kind.of shape).map (kind => { name, kind, nullable = False })

def ColumnFact.ofFields: (fields: List Described.Field) → Option (List ColumnFact)
  | [] => Some []
  | [{ name, shape, default = _ }, ..rest] =>
    (ColumnFact.of name shape).flatMap (first => (ColumnFact.ofFields rest).map (others => [first, ..others]))

--| The columns a described type is stored in, if it is a record of columns.
def ColumnFact.ofShape: (shape: Described.Shape) → Option (List ColumnFact)
  | SRecord _ fields => ColumnFact.ofFields fields
  | _ => None

def fieldsOf: (shape: Described.Shape) → List Described.Field
  | SRecord _ fields => fields
  | _ => []

--| A cell as the data of a field of this shape, or why it isn't one.
@[noReceiver]
def Cell.toData (column: Text): (shape: Described.Shape) → (cell: Cell) → Result Described.Data Text
  | SOption _, Null => Ok (DCase 0 [])
  | SOption item, cell => (Cell.toData column item cell).map (data => DCase 1 [data])
  | _, Null => Err "column ${column} is null, and its field is not an Option"
  | SNat _, Whole number =>
    if number < 0 then Err "column ${column} holds ${number}, and its field is a Nat" else Ok (DNat number.toNat)
  | SInt _, Whole number => Ok (DInt number)
  | SText, Words text => Ok (DText text)
  | SBool, Flag bool => Ok (DBool bool)
  | SRecord _ [{ name = _, shape, default = _ }], cell => (Cell.toData column shape cell).map (data => DCase 0 [data])
  | shape, cell =>
    Err
      "column ${column} holds ${cell.describe}, and its field wants ${((Kind.of shape).map Kind.name).getOr "what no column holds"}"

--| The cell a field's data is stored as.
def Cell.ofData: (data: Described.Data) → Cell
  | DNat number => Whole number.toInt
  | DInt number => Whole number
  | DText text => Words text
  | DBool bool => Flag bool
  | DCase 1 [inner] => Cell.ofData inner
  | DCase 0 [inner] => Cell.ofData inner
  | _ => Null

def stepText: Described.Step → Text
  | InField name => name
  | AtItem index => "${index}"
  | AtEntry key => key

--| A row read as an `r` by `r`'s description: each field from the column of
--| its name. A column that is missing, null where the field isn't an
--| `Option`, or of another kind is refused by name; so is a row that breaks
--| a rule the type carries (a proof field), since reading proves it again.
def Row.read (row: Row) (described: Described r): Result r Text :=
  let cells := Result.traverse (fieldsOf described.shape) (field =>
    match row.lookup field.name with
      | None => Err "the row has no column ${field.name}"
      | Some cell => Cell.toData field.name field.shape cell)
  cells.flatMap (data =>
    (described.fromData (DCase 0 data)).mapError (refusal =>
      match refusal.path with
        | [] => "the row breaks its type's rule: ${refusal.problem}"
        | steps => "column ${Text.joinWith (steps.map stepText) "."}: ${refusal.problem}"))

@[noReceiver]
def Row.write (described: Described r) (value: r): Row := match described.toData value with
  | DCase 0 cells => (fieldsOf described.shape).zipWith cells (field data => (field.name, Cell.ofData data))
  | _ => []

--| A table, described from the type of its rows. `k` is the key's own type:
--| the key is not a field of `r`.
type Table (k: Type) (r: Type) = {
  name: Text,
  described: Described r,
  key: Nat → k,
  keyOf: k → Nat,
  unique: List Text,
  references: List (Text, Text)
}

--| The table called `name` whose rows are `r`s. Refused when compiled if
--| `r` isn't a record of columns.
def Table.of (r: Type) [auto codec: Json.Codec r] (name: Text) (key: Nat → k) (keyOf: k → Nat)
    [auto flat: (ColumnFact.ofShape (Json.shapeOf r)).isSome = True]:
    Table k r :=
  { name, described = codec.described, key, keyOf, unique = [], references = [] }

--| What the program claims of the schema: the table's facts as its type has them.
def Table.claim (table: Table k r): TableFact := {
  name = table.name,
  columns = (ColumnFact.ofShape table.described.shape).getOr [],
  unique = table.unique,
  references = table.references
}

-- The ability

type Sql.Test = | Is (cell: Cell) | AtLeast (least: Int)

--| A condition on one column.
type Sql.Cond = { column: Text, must: Sql.Test }

--| What can be asked. The first four are the table functions' statements
--| (design B) and `Select` the least of a filter; `Written` is SQL text
--| with its values apart, which no fake can run.
type Sql.Request =
  | Find (table: Text) (key: Nat) (lock: Bool) -- `lock`: held until the transaction ends
  | Insert (table: Text) (row: Row)
  | Update (table: Text) (key: Nat) (row: Row)
  | Select (table: Text) (conds: List Sql.Cond)
  | Written (text: Text) (values: List Cell)

--| A transaction's beginning and end, and a request's end (`Rest`), where
--| nothing may be left open.
type Sql.Edge = | Begin | Commit | Rest

ability Sql where
  --| Runs one request and gives its rows, each with its key in column `id`.
  ask: Sql.Request → {Sql} Result (List Row) Sql.Error
  --| `ask` from so many transactions deep: only `Sql.transaction` performs it.
  within: (Nat, Sql.Request) → {Sql} Result (List Row) Sql.Error
  --| An edge, so many transactions deep: `Sql.transaction` is the way to call it.
  step: (Nat, Sql.Edge) → {Sql} Result () Sql.Error

--| For a log. A server's message may quote a value, so only a message of
--| ours (`row`, and the codes of class 08) is in it.
def Sql.Error.describe (error: Sql.Error): Text :=
  if error.code == "row" ∨ error.code.startsWith "08" then "${error.message} (${error.code})"
  else "error ${error.code}" ++ (if error.constraint == "" then "" else " (${error.constraint})")

def Sql.refusal (code constraint message: Text): Result a Sql.Error := Err { code, constraint, message }

--| A request as SQL with its values apart. Names are quoted, since a column
--| may be called `order`.
def Sql.Request.statement: Sql.Request → (Text, List (Option Text))
  | Find table key lock =>
    ("select * from \"${table}\" where id = $1" ++ (if lock then " for update" else ""), [Some "${key}"])
  | Insert table row =>
    let names := Text.joinWith (row.map ((name, _) => "\"${name}\"")) ", "
    let places := Text.joinWith (row.withIndex.map ((index, _) => "$${index + 1}")) ", "
    ("insert into \"${table}\" (${names}) values (${places}) returning id", row.map (.snd >> .written))
  | Update table key row =>
    let sets := Text.joinWith (row.withIndex.map ((index, (name, _)) => "\"${name}\" = $${index + 1}")) ", "
    ("update \"${table}\" set ${sets} where id = $${row.length + 1}", row.map (.snd >> .written) ++ [Some "${key}"])
  | Select table conds =>
    let (tests, values) := conds.foldLeft ([], []) ((tests, values) cond =>
      let place := "$${values.length + 1}"
      match cond.must with
        | Is Null => (tests ++ ["\"${cond.column}\" is null"], values)
        | Is cell => (tests ++ ["\"${cond.column}\" = ${place}"], values ++ [cell.written])
        | AtLeast least => (tests ++ ["\"${cond.column}\" >= ${place}"], values ++ [Some "${least}"]))
    let filter := if tests.isEmpty then "" else " where ${Text.joinWith tests " and "}"
    ("select * from \"${table}\"${filter} order by id", values)
  | Written text values => (text, values.map .written)

--| Whether a constraint's refusal of it is an answer rather than a fault.
def Sql.Request.canClash: Sql.Request → Bool := matches | Insert _ _

--| A cell as a parameter's text; `None` for null.
def Cell.written: Cell → Option Text
  | Null => None
  | Whole number => Some "${number}"
  | Words text => Some text
  | Flag bool => Some (if bool then "t" else "f")

--| A column's value as a cell, by its type's number (pg_type.dat).
def Cell.ofColumn (name: Text) (type': Nat): (value: Option Bytes) → Result Cell Sql.Error
  | None => Ok Null
  | Some bytes =>
    let bad := (why: Text) => ({ code = "row", constraint = "", message = "column ${name} ${why}" }: Sql.Error)
    match bytes.toText with
      | None => Err (bad "isn't UTF-8")
      | Some text =>
        match type' with
          | 20 | 21 | 23 =>
            match text.toInt with
              | Some number => Ok (Whole number)
              | None => Err (bad "isn't a whole number")
          | 25 | 1043 => Ok (Words text)
          | 16 => Ok (Flag (text == "t"))
          | _ => Err (bad "has type number ${type'}, which has no cell")

def Answer.toRows (answer: Answer): Result (List Row) Sql.Error := Result.traverse answer.rows (values =>
  Result.traverse (answer.columns.zip values) (((name, type'), value) =>
    (Cell.ofColumn name type' value).map (cell => (name, cell))))

def Sql.rows (request: Sql.Request): {Sql, Fail} List Row := ((Sql.ask request).mapError .describe).orFail

--| The rows of written SQL, each read as an `r` by its description.
def Sql.query (r: Type) [auto codec: Json.Codec r] (text: Text) (values: List Cell): {Sql, Fail} List r :=
  (Sql.rows (Written text values)).map (row => (row.read codec.described).orFail)

--| `work` with each statement and edge marked as one transaction deeper.
def Sql.marked (work: () → {Sql | e} a): {Sql | e} a :=
  handle work() with
    | return result => result
    | Sql.ask request, resume => resume (Sql.within (1, request))
    | Sql.within asked, resume => resume (Sql.within (asked.fst + 1, asked.snd))
    | Sql.step asked, resume => resume (Sql.step (asked.fst + 1, asked.snd))

--| One transaction round `work`: committed when it returns. When it throws
--| or fails nothing here runs again: the handler takes its writes back at the
--| next operation that comes from outside it, seen by its depth.
def Sql.scope (work: () → {Sql, Fail | e} a): {Sql, Fail | e} a :=
  let _ := Sql.step (0, Begin)
  let result := Sql.marked work
  match Sql.step (0, Commit) with
    | Ok _ => result
    | Err error =>
      Fail.fail
        ((if error.code == "08007" then "nobody knows whether the transaction was saved: "
          else "the transaction wasn't saved: ")
          ++ error.describe)

def Cell.fits (cell: Cell) (column: ColumnFact): Bool := match cell with
  | Null => column.nullable
  | Whole _ => column.kind == WholeKind
  | Words _ => column.kind == WordsKind
  | Flag _ => column.kind == FlagKind

--| Whether a column of this kind can be compared so.
def Sql.Cond.suits (cond: Sql.Cond) (column: ColumnFact): Bool := match cond.must with
  | Is cell => cell.fits column
  | AtLeast _ => column.kind == WholeKind

--| Why this test can't be put to this column of the table; `[]` if it can.
def Table.cant (table: Table k r) (column: Text) (must: Sql.Test): List Text :=
  match table.claim.columns.find (fact => fact.name == column) with
    | None => ["${table.name} has no column ${column}"]
    | Some fact =>
      if ({ column, must }: Sql.Cond).suits fact then []
      else ["column ${column} holds ${fact.kind.name}, and can't be compared with that"]

--| A condition on a column of the table, checked when compiled: a column
--| the row's type doesn't have, or a value of another kind, is refused.
def Table.on (table: Table k r) (column: Text) (must: Sql.Test) [auto known: table.cant column must = []]: Sql.Cond :=
  { column, must }

-- The table functions

--| A write a constraint refused: a unique column's value is taken, or a
--| referenced row is missing.
type Sql.Clash = | Taken (column: Text) | Missing (column: Text)

def keyOfRow (row: Row): {Fail} Nat := match row.lookup "id" with
  | Some (Whole number) => number.toNat
  | _ => Fail.fail "the row has no key in column id"

def Table.readRow (table: Table k r) (row: Row): {Fail} (k, r) :=
  let value := ((row.read table.described).mapError (why => "${table.name}: ${why}")).orFail
  (table.key (keyOfRow row), value)

--| The row with this key.
def Table.find (table: Table k r) (id: k): {Sql, Fail} Option r :=
  match Sql.rows (Find table.name (table.keyOf id) False) with
    | [] => None
    | [row, .._] => Some (table.readRow row).snd

--| The rows that meet every condition, in key order.
def Table.where (table: Table k r) (conds: List Sql.Cond): {Sql, Fail} List (k, r) :=
  (Sql.rows (Select table.name conds)).map table.readRow

--| Stores a new row and gives its key, or the constraint that refused it.
def Table.insert (table: Table k r) (value: r): {Sql, Fail} Result k Sql.Clash :=
  match Sql.ask (Insert table.name (Row.write table.described value)) with
    | Ok [row, .._] => Ok (table.key (keyOfRow row))
    | Ok [] => Fail.fail "an insert gave no key"
    | Err error =>
      -- a constraint's name is paired with its column by Postgres's own habit
      -- here; `Schema.sw` would carry the pairs
      let taken := table.unique.find (column => error.constraint == "${table.name}_${column}_key")
      let missing := table.references.find ((column, _) => error.constraint == "${table.name}_${column}_fkey")
      match error.code, taken, missing with
        | "23505", Some column, _ => Err (Taken column)
        | "23503", _, Some (column, _) => Err (Missing column)
        | _, _, _ => Fail.fail error.describe

--| The row with this key changed by `change`, if there is one; the row
--| afterwards. `change` may refuse, by throwing: nothing is written then. The
--| row is locked from its reading to its writing, so this is a transaction.
def Table.change (table: Table k r) (id: k) (change: r → {e} r): {Sql, Fail | e} Option r := Sql.scope (() =>
  match Sql.rows (Find table.name (table.keyOf id) True) with
    | [] => None
    | [row, .._] =>
      let after := change (table.readRow row).snd
      let _ := Sql.rows (Update table.name (table.keyOf id) (Row.write table.described after))
      Some after)

-- Part 5: a transaction that runs again

--| Whether the server took the whole transaction back for a reason that
--| running it again can cure: a serialization failure, or a deadlock.
def Sql.Error.conflict (error: Sql.Error): Bool := error.code == "40001" ∨ error.code == "40P01"

--| How one run of a transaction's body ended.
type Sql.Attempt (r: Type) (a: Type) =
  | Returned (value: a)
  | Declined (refusal: r)
  | Failed (why: Text)
  | Conflict (error: Sql.Error)

--| One run of `work`, its statements two scopes deeper: the transaction's
--| own, and a savepoint under the body. A conflict is seen here, in a
--| statement's answer, and the body never hears of it: the rest of the body
--| is dropped, so it can't swallow the error and go on. A transaction inside
--| `work` is dropped with it, since its statements pass through here first.
def Sql.attempt (work: () → {Sql, Fail, Throw r | e} a): {Sql | e} Sql.Attempt r a :=
  handle Fail.toResult (() => Throw.toResult work) with
    | return outcome =>
      match outcome with
        | Ok (Ok value) => Returned value
        | Ok (Err refusal) => Declined refusal
        | Err why => Failed why
    | Sql.ask request, resume =>
      match Sql.within (2, request) with
        | Err error if error.conflict => Conflict error
        | answer => resume answer
    | Sql.within asked, resume =>
      match Sql.within (asked.fst + 2, asked.snd) with
        | Err error if error.conflict => Conflict error
        | answer => resume answer
    | Sql.step asked, resume =>
      match Sql.step (asked.fst + 2, asked.snd) with
        | Err error if error.conflict => Conflict error
        | answer => resume answer

--| `work` as one transaction, run again from its beginning when the server
--| takes it back for a conflict, `left` more times at most.
--|
--| A value or a refusal leaves only after `COMMIT` is answered by `COMMIT`:
--| what the body read "must not be considered valid until the transaction
--| which read it has successfully committed" (PostgreSQL, 13.2.3). So a
--| refusal's writes are taken back to the savepoint, and then its reads are
--| committed. A failure of any other kind is never run again; nor is a
--| `COMMIT` whose answer was lost, since it may have been saved.
def Sql.rerunning (work: () → {Sql, Fail, Throw r | e} a) (tries: Nat): (left: Nat) → {Sql, Fail, Throw r | e} a
  | 0 => Fail.fail "the transaction met a conflict on each of its ${tries} tries; nothing of it was saved"
  | Succ left =>
    let _ := Sql.step (0, Begin)
    let _ := Sql.step (1, Begin)
    let unsaved := (error: Sql.Error) =>
      (if error.code == "08007" then "nobody knows whether the transaction was saved: "
       else "the transaction wasn't saved: ")
        ++ error.describe
    match Sql.attempt work with
      | Conflict _ => Sql.rerunning work tries left
      | Failed why => Fail.fail why
      | Returned value =>
        let _ := Sql.step (1, Commit)
        match Sql.step (0, Commit) with
          | Ok _ => value
          | Err error => if error.conflict then Sql.rerunning work tries left else Fail.fail (unsaved error)
      | Declined refusal =>
        match Sql.step (0, Commit) with
          | Ok _ => Throw.throw refusal
          | Err error => if error.conflict then Sql.rerunning work tries left else Fail.fail (unsaved error)

--| What a program writes. The body's row is closed: the database, a failure
--| and the program's own refusal, and nothing else, so nothing it does
--| outside the database can happen twice.
def Sql.transaction (tries: Nat) (work: () → {Sql, Fail, Throw r} a): {Sql, Fail, Throw r} a :=
  Sql.rerunning work tries tries

-- Part 6: the scenarios, against a real server

type Refusal = | NoSeats | Barred

def Dial.relayed (listener: Listener) (prog: () → {Dial, Net | e} a): {Net | e} a :=
  handle prog() with
    | return result => result
    | Dial.connect _, resume => resume (Net.accept listener)

def realSettings: Settings :=
  { to = { host = "db", port = 5432 }, user = "me", database = "desk", within = Duration.ofSeconds 30 }

def raw (sql: Text) (values: List Cell): {Sql} Text := match Sql.ask (Written sql values) with
  | Ok rows => "${rows.length} rows"
  | Err error => "${error.code} ${error.message}"

def sql (text: Text) (values: List Cell): {Sql, Fail} List Row := Sql.rows (Written text values)

def whole (rows: List Row) (column: Text): {Fail} Int := match rows with
  | [] => Fail.fail "no row"
  | [row, .._] =>
    match row.lookup column with
      | Some (Whole number) => number
      | _ => Fail.fail "no number in ${column}"

--| Books a seat at event 1 and gives its number. `note` is a comment for
--| rival.py, on the insert.
def book (who note: Text): {Sql, Fail, Throw Refusal} Int :=
  let seats := whole (sql "select seats from events where id = 1" []) "seats"
  let taken := whole (sql "select count(*) as taken from bookings where event = 1" []) "taken"
  Throw.ensure (taken < seats) NoSeats
  let _ := sql "insert into bookings (event, who) values (1, $1) ${note}" [Words who]
  taken + 1

def outcome (prog: () → {Fail, Throw Refusal | e} Int): {e} Text := match Fail.toResult (() => Throw.toResult prog) with
  | Ok (Ok seat) => "returned ${seat}"
  | Ok (Err NoSeats) => "refused: no seats"
  | Ok (Err Barred) => "refused: barred"
  | Err why => "failed: ${why}"

def booked(): {Sql} Text := match Sql.ask (Written "select who from bookings order by id" []) with
  | Err error => error.code
  | Ok rows =>
    Text.joinWith
      (rows.map (row =>
        match row.lookup "who" with
          | Some (Words who) => who
          | _ => "?"))
      ", "

def scenario (listener: Listener) (name: Text) (seats: Nat) (prog: () → {Sql, Dial, Net, Clock} Text):
    {IO, Net, Clock} () :=
  let told := Dial.relayed listener (() =>
    Sql.overNet realSettings (_ => ()) (() =>
      let _ := raw "delete from bookings /* scenario: ${name} */" []
      let _ := raw "update events set seats = ${seats}" []
      let told := prog ()
      "${told}; booked: [${booked ()}]"))
  IO.print "${name}: ${told}"

def rivalNow: Text := "/* rival now: book x1 */"

def rivalAtCommit: Text := "/* rival at commit: book x1 */"

def scenarios (listener: Listener): {IO, Net, Clock} () :=
  let run := scenario listener
  run "the tables" 1 (() =>
    Text.joinWith
      [
        raw "drop table if exists bookings, events" [],
        raw "create table events (id bigint primary key, seats bigint not null)" [],
        raw
            "create table bookings (id bigint generated always as identity primary key, event bigint not null, who text not null)"
            [],
        raw "insert into events values (1, 1)" []
      ]
      ", ")
  run "nobody else" 1 (() => outcome (() => Sql.transaction (tries := 3) (() => book "ada" "")))
  run "a conflict on a statement, one seat" 1 (() =>
    outcome (() => Sql.transaction (tries := 3) (() => book "ada" rivalNow)))
  run "a conflict on a statement, two seats" 2 (() =>
    outcome (() => Sql.transaction (tries := 3) (() => book "ada" rivalNow)))
  run "a conflict at COMMIT, one seat" 1 (() =>
    outcome (() => Sql.transaction (tries := 3) (() => book "ada" rivalAtCommit)))
  run "a conflict at COMMIT, two seats" 2 (() =>
    outcome (() => Sql.transaction (tries := 3) (() => book "ada" rivalAtCommit)))
  run "a conflict on every try" 100 (() =>
    outcome (() => Sql.transaction (tries := 3) (() => book "ada" "/* rival at commit: book x9 */")))
  run "a refusal, nobody else" 0 (() => outcome (() => Sql.transaction (tries := 3) (() => book "ada" "")))
  run "a refusal after a write" 5 (() =>
    outcome (() =>
      Sql.transaction (tries := 3) (() =>
        let _ := book "ada" ""
        Throw.throw Barred)))
  run "a refusal after a write, a rival at its COMMIT" 5 (() =>
    outcome (() =>
      Sql.transaction (tries := 3) (() =>
        let _ := book "ada" rivalAtCommit
        Throw.throw Barred)))
  run "a transaction inside another, a conflict in the inner one" 5 (() =>
    outcome (() =>
      Sql.transaction (tries := 3) (() =>
        let first := book "ada" ""
        let second := Sql.transaction (tries := 3) (() => book "bob" rivalNow)
        first * 10 + second)))
  run "a refusal inside, caught outside" 5 (() =>
    outcome (() =>
      Sql.transaction (tries := 3) (() =>
        let inner: Result Int Refusal := Throw.toResult (() =>
          Sql.transaction (tries := 3) (() =>
            let _ := book "bob" ""
            Throw.throw Barred))
        let seat := book "ada" ""
        if inner.isErr then seat + 100 else seat)))
  run "State inside the body" 2 (() =>
    outcome (() =>
      Sql.transaction (tries := 3) (() =>
        let (count, seat) := State.run 0 (() =>
          State.modify (count => count + 1)
          book "ada" rivalNow)
        count * 100 + seat)))
  run "State outside, the body's row left open" 2 (() =>
    let (sent, told) := State.run 0 (() =>
      outcome (() =>
        Sql.rerunning
          (() =>
            State.modify (sent => sent + 1)
            book "ada" rivalNow)
          3
          3))
    "${told}, and ${sent} confirmations sent")
  run "the connection lost at COMMIT, which the server had" 5 (() =>
    outcome (() => Sql.transaction (tries := 3) (() => book "ada" "/* relay: lose commit passed */")))
  run "the connection lost at COMMIT, which the server never had" 5 (() =>
    outcome (() => Sql.transaction (tries := 3) (() => book "ada" "/* relay: lose commit swallowed */")))

def main(): {IO} () := Net.real (() =>
  Clock.real (() =>
    match Net.listen (Net.Interface.Loopback, 55432) with
      | Err error => IO.print (Http.Serve.why error)
      | Ok listening => scenarios listening.listener))
