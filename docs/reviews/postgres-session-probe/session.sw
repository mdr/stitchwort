-- A probe of docs/proposals/postgres.md (SW-7860): the client's conversation
-- with a Postgres server, written as a program over a pretend network, with
-- the typed layer of docs/reviews/typed-database-probe/desk.sw on top of it.
--
--   $ stitchwort test session.sw
--
--   $ stitchwort run session.sw      (against a real server, with relay.py: part 8)
--
-- Part 1 is the wire: bytes to messages and back. Part 2 is one exchange, a
-- state machine over messages. Part 3 keeps a connection and its transactions
-- over a network. Part 4 is the typed layer, cut down from desk.sw as its
-- patch leaves it. Parts 1 to 4 would be std. Part 5 is a pretend server that
-- speaks the protocol; part 6 the desk; part 7 the tests; part 8 the
-- same program and a real server. Sign-in is trust or a plain password.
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

def Scope.opener (scope: Scope): Text := if scope.name == "" then "BEGIN" else "SAVEPOINT ${scope.name}"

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
def Sql.transaction (work: () → {Sql, Fail | e} a): {Sql, Fail | e} a :=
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
def Table.change (table: Table k r) (id: k) (change: r → {e} r): {Sql, Fail | e} Option r := Sql.transaction (() =>
  match Sql.rows (Find table.name (table.keyOf id) True) with
    | [] => None
    | [row, .._] =>
      let after := change (table.readRow row).snd
      let _ := Sql.rows (Update table.name (table.keyOf id) (Row.write table.described after))
      Some after)

-- Part 5: a pretend server that speaks the protocol

type Stored = { fact: TableFact, rows: Map Nat Row, next: Nat }

type Store = Map Text Stored

def Stored.keyed (key: Nat) (row: Row): Row := [("id", Whole key.toInt), ..row]

--| What a database checks of a row before it stores it: its columns, their
--| kinds and nulls, the unique columns, and the references.
def Store.check (store: Store) (stored: Stored) (self: Option Nat) (row: Row): Result () Sql.Error :=
  let table := stored.fact.name
  let data := stored.fact.columns.filter (column => column.name != "id")
  match row.find ((name, _) => ¬data.any (column => column.name == name)) with
    | Some (name, _) => Sql.refusal "42703" "" "column \"${name}\" of relation \"${table}\" does not exist"
    | None =>
      match data.find (column => ¬((row.lookup column.name).getOr Null).fits column) with
        | Some column =>
          if (row.lookup column.name).getOr Null == Null then
            Sql.refusal "23502" ""
              "null value in column \"${column.name}\" of relation \"${table}\" violates not-null constraint"
          else Sql.refusal "42804" "" "column \"${column.name}\" is of type ${column.kind.name}"
        | None =>
          let others := stored.rows.toList.filter ((key, _) => Some key != self)
          match stored.fact.unique.find (column =>
            others.any ((_, other) => other.lookup column == row.lookup column)) with
            | Some column =>
              Sql.refusal "23505"
                "${table}_${column}_key"
                "duplicate key value violates unique constraint \"${table}_${column}_key\""
            | None =>
              let dangling := stored.fact.references.find ((column, target) =>
                match (row.lookup column, store.get target) with
                  | (Some (Whole key), Some there) => ¬there.rows.contains key.toNat
                  | (Some Null, _) => False
                  | _ => True)
              match dangling with
                | Some (column, _) =>
                  Sql.refusal "23503"
                    "${table}_${column}_fkey"
                    "insert or update on table \"${table}\" violates foreign key constraint \"${table}_${column}_fkey\""
                | None => Ok ()

def Sql.Cond.holds (cond: Sql.Cond) (row: Row): Bool := match (cond.must, row.lookup cond.column) with
  | (Is cell, Some has) => has == cell
  | (AtLeast least, Some (Whole number)) => least ≤ number
  | _ => False

def Store.table (store: Store) (name: Text): Result Stored Sql.Error := match store.get name with
  | Some stored => Ok stored
  | None => Sql.refusal "42P01" "" "relation \"${name}\" does not exist"

--| What one request does to a store: its rows, and the store afterwards.
def Store.answer (store: Store): Sql.Request → Result (List Row, Store) Sql.Error
  | Find name key _ => (store.table name).map (stored => (((stored.rows.get key).map (Stored.keyed key)).toList, store))
  | Insert name row => (store.table name).flatMap (stored =>
    (store.check stored None row).map (_ =>
      (
        [Stored.keyed stored.next row],
        store.insert name { stored | rows = stored.rows.insert stored.next row, next = stored.next + 1 }
      )))
  | Update name key row => (store.table name).flatMap (stored =>
    (store.check stored (Some key) row).map (_ =>
      ([], store.insert name { stored | rows = stored.rows.insert key row })))
  | Select name conds => (store.table name).flatMap (stored =>
    match conds.find (cond => ¬stored.fact.columns.any (column => column.name == cond.column)) with
      | Some cond => Sql.refusal "42703" "" "column \"${cond.column}\" does not exist"
      | None =>
        match conds.find (cond =>
          ¬stored.fact.columns.any (column => column.name == cond.column ∧ cond.suits column)) with
          | Some cond => Sql.refusal "42883" "" "column \"${cond.column}\" can't be compared with that value"
          | None => Ok (
            stored.rows.toList.map ((key, row) => Stored.keyed key row)
              |> .filter (row => conds.all (cond => cond.holds row)),
            store
          ))
  | Written _ _ => Sql.refusal "42601" "" "syntax error"

--| One connection, as the server has it.
type Session = {
  parsed: Text,
  bound: List (Option Text),
  working: Store,
  inBlock: Bool,
  saves: List (Text, Store),
  failed: Bool, -- an error in this block, or since the last Sync outside one
  skipping: Bool, -- an error since the last Sync
  out: Bytes, -- sent, and not yet received
  open: Bool
}

--| What goes wrong with one write of the client's.
type Trouble =
  | DropsFirst -- hangs up without running it
  | DropsAfter -- runs it, then hangs up without an answer
  | HalfAnswer -- hangs up half way through the answer
  | Garbage -- answers in another protocol
  | Chatter -- a notice before every message
  | Silent -- runs it, and never answers
  | ShutsDown -- answers, then says it is shutting down, and hangs up

type Server = {
  committed: Store,
  sessions: List Session,
  written: Text → Store → Option (List (Text, Nat), List Row), -- its answers to SQL of the program's own
  troubles: List (Nat, Trouble), -- by the number of the write, sign-in's included
  writes: List Text, -- what each write asked, oldest first
  piece: Nat, -- how many bytes arrive at a time
  password: Text
}

def kindNumber: Kind → Nat
  | WholeKind => 20
  | WordsKind => 25
  | FlagKind => 16

--| A parameter's text as a column of this kind reads it.
def readParameter (kind: Kind): (value: Option Text) → Result Cell Sql.Error
  | None => Ok Null
  | Some text =>
    match kind with
      | WordsKind => Ok (Words text)
      | FlagKind => Ok (Flag (text == "t"))
      | WholeKind =>
        match text.toInt with
          | None => Sql.refusal "22P02" "" "invalid input syntax for type bigint: \"${text}\""
          | Some number =>
            if number < -9223372036854775808 ∨ 9223372036854775807 < number then
              Sql.refusal "22003" "" "value \"${text}\" is out of range for type bigint"
            else Ok (Whole number)

--| The condition each quoted name after the table's is part of, by the text
--| that follows it.
def readConditions (stored: Stored):
    (named: List (Text, Text)) → (values: List (Option Text)) → Result (List Sql.Cond) Sql.Error
  | [], _ => Ok []
  | [(name, after), ..rest], values =>
    match stored.fact.columns.find (column => column.name == name) with
      | None => Sql.refusal "42703" "" "column \"${name}\" does not exist"
      | Some column =>
        if after.startsWith " is null" then
          (readConditions stored rest values).map (others => [{ column = name, must = Is Null }, ..others])
        else
          match values with
            | [] => Sql.refusal "08P01" "" "too few parameters"
            | [value, ..values] => (readParameter column.kind value).flatMap (cell =>
              (readConditions stored rest values).map (others =>
                let must := match after.startsWith " >=", cell with
                  | True, Whole least => AtLeast least
                  | _, _ => Is cell
                [{ column = name, must }, ..others]))

--| Every quoted name in `sql`, each with the text up to the next.
def quotedNames: (pieces: List Text) → List (Text, Text)
  | [_, name, after, ..rest] => [(name, after), ..quotedNames [after, ..rest]]
  | _ => []

--| The request `Sql.Request.statement` wrote as `sql`, and its answer's
--| columns: as much SQL as the typed layer writes.
def understand (store: Store) (sql: Text) (values: List (Option Text)):
    Result (Sql.Request, List (Text, Nat)) Sql.Error :=
  match quotedNames (sql.splitOn "\"").toList with
    | [] => Sql.refusal "42601" "" "syntax error"
    | [(table, _), ..named] => (store.table table).flatMap (stored =>
      let columns := stored.fact.columns.map (column => (column.name, kindNumber column.kind))
      let cells := Result.traverse (named.zip values) (((name, _), value) =>
        match stored.fact.columns.find (column => column.name == name) with
          | None => Sql.refusal "42703" "" "column \"${name}\" does not exist"
          | Some column => (readParameter column.kind value).map (cell => (name, cell)))
      let key := (value: Option (Option Text)) =>
        (readParameter WholeKind (value.getOr None)).map (match
          | Whole number => number.toNat
          | _ => 0)
      if sql.startsWith "insert" then cells.map (row => (Insert table row, [("id", 20)]))
      else if sql.startsWith "update" then
        cells.flatMap (row => (key values.last).map (key => (Update table key row, [])))
      else if sql.contains "where id = $1" then
        (key values.head).map (key => (Find table key (sql.endsWith "for update"), columns))
      else (readConditions stored named values).map (conds => (Select table conds, columns)))

def complete (tag: Text): Bytes := framed "C" [cstring tag]

def errorBytes (tag: Text) (error: Sql.Error): Bytes :=
  framed tag
    ([("S", "ERROR"), ("C", error.code), ("M", error.message), ("n", error.constraint)].flatMap ((code, text) =>
      if text == "" then [] else [code.utf8, cstring text])
      ++ [number 1 0])

def rowDescription: (columns: List (Text, Nat)) → Bytes
  | [] => framed "n" []
  | columns =>
    framed "T"
      ([number 2 columns.length]
        ++ columns.flatMap ((name, type') =>
          [cstring name, number 4 0, number 2 0, number 4 type', number 2 8, number 4 4294967295, number 2 0]))

def dataRow (columns: List (Text, Nat)) (row: Row): Bytes :=
  framed "D" ([number 2 columns.length] ++ columns.map ((name, _) => parameter ((row.lookup name).getOr Null).written))

--| The session once its block has ended with this in the tables.
def Session.ended (session: Session) (tag: Text) (working: Store): (List (Text, Nat), List Bytes, Session) :=
  ([], [complete tag], { session | working, inBlock = False, saves = [], failed = False })

--| A statement run: its answer's columns, what Execute says, and the session after.
def Session.run (session: Session) (server: Server): Result (List (Text, Nat), List Bytes, Session) Sql.Error :=
  let sql := session.parsed
  if sql == "ROLLBACK" then Ok (session.ended "ROLLBACK" server.committed)
  else if sql == "COMMIT" then
    -- a failed block's COMMIT is no error: only its tag says so
    if session.failed then Ok (session.ended "ROLLBACK" server.committed)
    else Ok (session.ended "COMMIT" session.working)
  else
    match sql.stripPrefix "ROLLBACK TO SAVEPOINT " with
      | Some name =>
        match session.saves.lookup name with
          | None => Sql.refusal "3B001" "" "savepoint \"${name}\" does not exist"
          | Some saved => Ok (
            [],
            [complete "ROLLBACK"],
            { session | working = saved, failed = False, saves = session.saves.dropWhile ((other, _) => other != name) }
          )
      | None =>
        if session.failed then
          Sql.refusal "25P02" "" "current transaction is aborted, commands ignored until end of transaction block"
        else if sql == "BEGIN" then Ok ([], [complete "BEGIN"], { session | inBlock = True })
        else
          match sql.stripPrefix "SAVEPOINT ", sql.stripPrefix "RELEASE SAVEPOINT " with
            | Some name, _ =>
              if ¬session.inBlock then Sql.refusal "25P01" "" "SAVEPOINT can only be used in transaction blocks"
              else Ok ([], [complete "SAVEPOINT"], { session | saves = [(name, session.working), ..session.saves] })
            | _, Some name =>
              if (session.saves.lookup name).isNone then Sql.refusal "3B001" "" "savepoint \"${name}\" does not exist"
              else
                Ok (
                  [],
                  [complete "RELEASE"],
                  { session | saves = (session.saves.dropWhile ((other, _) => other != name)).drop 1 }
                )
            | _, _ =>
              match server.written sql session.working with
                | Some (columns, rows) =>
                  Ok (columns, rows.map (dataRow columns) ++ [complete "SELECT ${rows.length}"], session)
                | None => (understand session.working sql session.bound).flatMap ((request, columns) =>
                  (session.working.answer request).map ((rows, working) =>
                    (columns, rows.map (dataRow columns) ++ [complete "DONE ${rows.length}"], { session | working })))

def Session.refuse (session: Session) (error: Sql.Error): (Session, List Bytes) :=
  ({ session | failed = True, skipping = True }, [errorBytes "E" error])

--| What the server does with one message, and says.
def Session.hear (session: Session) (server: Server) (tag: Nat) (body: Bytes): (Session, List Bytes) := match tag with
  | 83 =>
    let status :=
      if ¬session.inBlock then "I"
      else if session.failed then "E"
      else "T"
    let working := if ¬session.inBlock ∧ session.failed then server.committed else session.working
    ({ session | working, skipping = False, failed = session.failed ∧ session.inBlock }, [framed "Z" [status.utf8]])
  | _ if session.skipping => (session, [])
  | 80 => ({ session | parsed = ((body.slice 1 (body.length - 3)).toText).getOr "" }, [framed "1" []])
  | 66 =>
    let values := (dataValues (toNumber (body.slice 4 6)) (body.slice 6 (body.length - 2))).getOr []
    ({ session | bound = values.map (value => value.flatMap .toText) }, [framed "2" []])
  | 68 =>
    -- described before it is run, so an error waits for Execute
    match session.run server with
      | Ok (columns, _, _) => (session, [rowDescription columns])
      | Err _ => (session, [rowDescription []])
  | 69 =>
    match session.run server with
      | Ok (_, said, after) => (after, said)
      | Err error => session.refuse error
  | _ => (session, [])

--| The type and body of each message in one write.
def messagesOf: (fuel: Nat) → (bytes: Bytes) → List (Nat, Bytes)
  | Zero, _ => []
  | Succ fuel, bytes =>
    match bytes.uncons with
      | None => []
      | Some (tag, after) =>
        let length := toNumber (after.take 4)
        [(tag.value, after.slice 4 length), ..messagesOf fuel (after.drop length)]

def welcome: List Bytes := [
  framed "R" [number 4 0],
  framed "S" [cstring "server_version", cstring "19.1"],
  framed "K" [number 4 71, number 4 12345],
  framed "Z" ["I".utf8]
]

--| What a write says, for the tests: its statements.
def asked (messages: List (Nat, Bytes)): Text :=
  Text.joinWith
    (messages.filterMap ((tag, body) =>
      if tag == 80 then (body.slice 1 (body.length - 3)).toText
      else if tag == 88 then Some "bye"
      else None))
    "; "

--| The server after one write on the session at `index`.
def Server.take (server: Server) (index: Nat) (session: Session) (bytes: Bytes): Server :=
  let trouble := server.troubles.lookup server.writes.length
  let first := bytes.get 0 == Byte.ofNat 0
  let messages := if first then [] else messagesOf bytes.length bytes
  let (after, said) :=
    if first then (session, if server.password == "" then welcome else [framed "R" [number 4 3]])
    else
      match messages with
        | [(112, given)] =>
          if given == cstring server.password then (session, welcome)
          else
            (
              { session | open = False },
              [errorBytes "E" { code = "28P01", constraint = "", message = "password authentication failed" }]
            )
        | _ => messages.foldLeft (session, []) ((session, said) (tag, body) =>
          let (after, more) := session.hear server tag body
          (after, said ++ more))
  let notice := errorBytes "N" { code = "01000", constraint = "", message = "somebody else's news" }
  let whole := Bytes.concat said
  let (ran, open, out) := match trouble with
    | None => (True, True, whole)
    | Some DropsFirst => (False, False, Bytes.empty)
    | Some DropsAfter => (True, False, Bytes.empty)
    | Some HalfAnswer => (True, False, whole.take (whole.length / 2))
    | Some Garbage => (True, True, "HTTP/1.1 400 Bad Request\r\n\r\n".utf8)
    | Some Chatter => (True, True, Bytes.concat (said.flatMap (bytes => [notice, bytes])))
    | Some Silent => (True, True, Bytes.empty)
    | Some ShutsDown =>
      let news := errorBytes "E" { code = "57P01", constraint = "", message = "terminating connection" }
      (True, False, whole.append news)
  -- saved once the last block or statement of the write has ended
  let committed := if ran ∧ ¬after.inBlock then after.working else server.committed
  { server |
    committed,
    writes = server.writes ++ [if first then "hello" else asked messages],
    sessions = server.sessions.set index { after | open = open ∧ after.open, out = session.out.append out }
  }

def firstNumber: Nat := 1000000

--| `Dial.connect` reaches the pretend server.
def Server.dialled (prog: () → {Dial, State Server | e} a): {State Server | e} a :=
  handle prog() with
    | return result => result
    | Dial.connect _, resume =>
      let server := State.get ()
      let session: Session := {
        parsed = "",
        bound = [],
        working = server.committed,
        inBlock = False,
        saves = [],
        failed = False,
        skipping = False,
        out = Bytes.empty,
        open = True
      }
      State.put { server | sessions = server.sessions ++ [session] }
      resume (Ok (Socket.fromNumber (firstNumber + server.sessions.length)))

--| The pretend server's side of its own sockets; every other socket is the
--| network's.
def Server.talking (prog: () → {Net, Clock, State Server | e} a): {Net, Clock, State Server | e} a :=
  let first := firstNumber
  let mine := (socket: Socket) => first ≤ socket.toNumber
  handle prog() with
    | return result => result
    | Net.send (socket, pieces, limit), resume =>
      if ¬mine socket then resume (Net.send (socket, pieces, limit))
      else
        let server := State.get ()
        let index := socket.toNumber - first
        match server.sessions.get index with
          | Some session if session.open =>
            State.put
              (server.take index
                { session | working = if session.inBlock then session.working else server.committed }
                (Bytes.concat pieces))
            resume (Ok ())
          | _ => resume (Err Net.Error.PeerGone)
    | Net.receive (socket, limit), resume =>
      if ¬mine socket then resume (Net.receive (socket, limit))
      else
        let server := State.get ()
        let index := socket.toNumber - first
        match server.sessions.get index with
          | None => resume (Err Net.Error.Stale)
          | Some session =>
            if session.out.isEmpty then
              if session.open then
                Clock.pause limit
                resume (Ok Net.Received.TimedOut)
              else resume (Ok Net.Received.Closed)
            else
              State.put { server |
                sessions = server.sessions.set index { session | out = session.out.drop server.piece }
              }
              resume (Ok (Net.Received.Arrived (session.out.take server.piece)))
    | Net.close socket, resume =>
      if ¬mine socket then resume (Net.close socket)
      else
        let server := State.get ()
        let index := socket.toNumber - first
        State.put { server |
          sessions = match server.sessions.get index with
            | Some session => server.sessions.set index { session | open = False, out = Bytes.empty }
            | None => server.sessions
        }
        resume ()
    | Net.listen ask, resume => resume (Net.listen ask)
    | Net.accept listener, resume => resume (Net.accept listener)
    | Net.askedToStop _, resume => resume (Net.askedToStop ())
    | Net.sendWatching (socket, pieces, limit), resume =>
      if ¬mine socket then resume (Net.sendWatching (socket, pieces, limit)) else resume (Err Net.Error.Stale)
    | Net.finishSending socket, resume => resume (Net.finishSending socket)
    | Net.stopListening listener, resume => resume (Net.stopListening listener)
    | Net.connect ask, resume => resume (Net.connect ask)

--| The pretend server on the program's network.
def Server.overNet (prog: () → {Dial, Net, Clock, State Server | e} a): {Net, Clock, State Server | e} a :=
  Server.talking (() => Server.dialled prog)

-- Part 6: the lending desk, as its author writes it

-- Not `new Nat`: the mark refuses a new type over a plain `Nat`
-- (`@[json.digits]` goes on a field), so the key is a record and has no
-- constructor function.
@[json]
type ToolId = { @[json.digits] value: Nat }

def ToolId.of (value: Nat): ToolId := { value }

type LoanId = new Nat

--| A kind of tool: how many the library owns and how many are out. There
--| is no `Tool` with more out than owned.
@[json]
type Tool = {
  name: Text,
  @[json.digits] owned: Nat,
  @[json.digits] lent: Nat,
  ok: lent ≤ owned
}

--| A loan's length in days, from 1 to 30.
@[json]
type Days = { @[json.digits] days: Nat, ok: 1 ≤ days ∧ days ≤ 30 }

--| One loan of one tool; `back` once it is returned.
@[json]
type Loan = {
  tool: ToolId,
  member: Text,
  days: Days,
  back: Bool,
  note: Option Text
}

def Tools.table: Table ToolId Tool := { Table.of Tool "tools" ToolId.of (.value) | unique = ["name"] }

def Loans.table: Table LoanId Loan := { Table.of Loan "loans" LoanId (.value) | references = [("tool", "tools")] }

--| What `stitchwort sql schema` would write from the migrations.
def Schema.current: List TableFact := [
  {
    name = "tools",
    columns = [
      { name = "id", kind = WholeKind, nullable = False },
      { name = "name", kind = WordsKind, nullable = False },
      { name = "owned", kind = WholeKind, nullable = False },
      { name = "lent", kind = WholeKind, nullable = False }
    ],
    unique = ["name"],
    references = []
  },
  {
    name = "loans",
    columns = [
      { name = "id", kind = WholeKind, nullable = False },
      { name = "tool", kind = WholeKind, nullable = False },
      { name = "member", kind = WordsKind, nullable = False },
      { name = "days", kind = WholeKind, nullable = False },
      { name = "back", kind = FlagKind, nullable = False },
      { name = "note", kind = WordsKind, nullable = True }
    ],
    unique = [],
    references = [("tool", "tools")]
  }
]

def Tool.new (name: Text) (owned: Nat): Tool := { name, owned, lent = 0, ok = arithmetic }

--| The tool with one more out, or `None` when none is left.
def Tool.lendOne (tool: Tool): Option Tool :=
  if h: tool.lent < tool.owned then Some { tool | lent = tool.lent + 1, ok = h } else None

def Days.parse (days: Nat): Option Days := if h: 1 ≤ days ∧ days ≤ 30 then Some { days, ok = h } else None

-- The paper's five tasks (typed-database.md §2)

--| Task 1: a tool by its key.
def findTool (id: ToolId): {Sql, Fail} Option Tool := Tools.table.find id

--| Task 2: a member's loans of at least so many days.
def longLoansOf (member: Text) (days: Nat): {Sql, Fail} List (LoanId, Loan) :=
  Loans.table.where [Loans.table.on "member" (Is (Words member)), Loans.table.on "days" (AtLeast days.toInt)]

--| A loan that is out, with its tool's name: the row of task 3's join.
@[json]
type OnLoan = { member: Text, @[json.name "tool_name"] toolName: Text }

def onLoanText: Text :=
  "select l.member, t.name as tool_name from loans l join tools t on t.id = l.tool where not l.back order by l.id"

--| Task 3: the loans that are out, each with its tool's name.
def onLoan: {Sql, Fail} List OnLoan := Sql.query OnLoan onLoanText []

--| Task 4: a new kind of tool, whose name may be taken.
def addTool (name: Text) (owned: Nat): {Sql, Fail} Result ToolId Sql.Clash := Tools.table.insert (Tool.new name owned)

type Refusal = | NoSuchTool | NoneLeft

--| Task 5: lends one of a tool. The tool's count and the loan are written
--| in one transaction: both or neither.
def lend (id: ToolId) (member: Text) (days: Days): {Sql, Fail, Throw Refusal} LoanId := Sql.transaction (() =>
  let Some _ := Tools.table.change id (tool => Throw.need tool.lendOne NoneLeft) else Throw.throw NoSuchTool
  match Loans.table.insert { tool = id, member, days, back = False, note = None } with
    | Ok loan => loan
    | Err _ => Fail.fail "the tool went away inside the transaction")

@[json]
type LoanAsk = { member: Text, @[json.digits] days: Nat }

@[json]
type LoanView = {
  @[json.digits] id: Nat,
  @[json.digits] tool: Nat,
  member: Text,
  @[json.digits] days: Nat
}

def Refusal.refuse: Refusal → {Throw ApiError} a
  | NoSuchTool => Http.refuse Status.notFound "no_such_tool" "no tool has that number"
  | NoneLeft => Http.refuse Status.conflict "none_left" "every one of those is out"

def Paths.loans: Http.Path (Nat, LoanAsk) :=
  Http.Path.from "tools" |> .hole (Hole.nat "id") |> .at "loans" |> .body LoanAsk

def respond (request: Request): {Sql, Throw ApiError, Fail} Response :=
  Http.Routes.respond
    [
      Route.on Post Paths.loans ((id, ask) =>
        let Some days := Days.parse ask.days
          else Http.refuse Status.unprocessable "days_refused" "a loan is for 1 to 30 days"
        match Throw.toResult (() => lend (ToolId.of id) ask.member days) with
          | Err refusal => refusal.refuse
          | Ok loan => Http.created ({ id = loan.value, tool = id, member = ask.member, days = ask.days }: LoanView))
    ]
    request

-- Part 7: the conversation, tested

def settings: Settings := { to = { host = "db", port = 5432 }, user = "desk", database = "desk", password = "sesame" }

def week: Days := { days = 7, ok = byDecision }

def month: Days := { days = 30, ok = byDecision }

--| The join, done by hand.
def joined (sql: Text) (store: Store): Option (List (Text, Nat), List Row) :=
  if sql != onLoanText then None
  else
    let tools := ((store.get "tools").map (.rows)).getOr Map.empty
    let loans := ((store.get "loans").map (.rows.values)).getOr []
    Some (
      [("member", 25), ("tool_name", 25)],
      loans.filterMap (loan =>
        match (loan.lookup "back", loan.lookup "tool", loan.lookup "member") with
          | (Some (Flag False), Some (Whole tool), Some member) =>
            ((tools.get tool.toNat).flatMap (.lookup "name")).map (name => [("member", member), ("tool_name", name)])
          | _ => None)
    )

def Server.empty: Server := {
  committed = (Schema.current.map (fact => (fact.name, ({ fact, rows = Map.empty, next = 1 }: Stored)))).toMap,
  sessions = [],
  written = joined,
  troubles = [],
  writes = [],
  piece = 65536,
  password = ""
}

--| Runs `prog` on `server`: the server afterwards, what `prog` gave or why it
--| failed, and how long it took in milliseconds.
def Server.run (server: Server) (prog: () → {Sql, Fail} a): (Server, Result a Text, Nat) :=
  Clock.fixed (Instant.ofSeconds 0) (() =>
    let (after, outcome) := State.run server (() =>
      (Net.scriptedTimed Net.Faults.none [] (() =>
        Server.overNet (() => Sql.overNet settings (_ => ()) (() => Fail.toResult prog)))).fst)
    (after, outcome, (Clock.elapsed ()).toMillis))

def Server.gives (server: Server) (prog: () → {Sql, Fail} a): Result a Text := (server.run prog).snd.fst

--| A server with two saws in it, and nothing heard yet.
def Server.stocked: Server := { (Server.empty.run (() => addTool "saw" 2)).fst | sessions = [], writes = [] }

def saw: ToolId := ToolId.of 1

--| How many saws are out and how many loans there are, by a new connection
--| with nothing wrong.
def Server.lent (server: Server): Result (Option Nat, Nat) Text :=
  { server | troubles = [] }.gives (() => ((findTool saw).map (.lent), (Loans.table.where []).length))

test "the five tasks through the bytes, however they are cut" := [1, 7, 65536].all (piece =>
  { Server.empty | piece }.gives (() =>
    let made := addTool "saw" 2
    let again := addTool "saw" 5
    let drill := addTool "drill" 1
    let first := Throw.toResult (() => lend (ToolId.of 1) "ada" week)
    let second := Throw.toResult (() => lend (ToolId.of 2) "ada" month)
    let none := Throw.toResult (() => lend (ToolId.of 2) "grace" week)
    let missing := Throw.toResult (() => lend (ToolId.of 9) "grace" week)
    (
      (made, again, drill),
      (first, second, none, missing),
      (findTool (ToolId.of 1)).map (tool => (tool.name, tool.owned, tool.lent)),
      (longLoansOf "ada" 10).map ((id, loan) => (id, loan.tool, loan.days.days)),
      onLoan
    ))
    == Ok (
      (Ok (ToolId.of 1), Err (Taken "name"), Ok (ToolId.of 2)),
      (Ok (LoanId 1), Ok (LoanId 2), Err NoneLeft, Err NoSuchTool),
      Some ("saw", 2, 1),
      [(LoanId 2, ToolId.of 2, 30)],
      [{ member = "ada", toolName = "saw" }, { member = "ada", toolName = "drill" }]
    ))

def lendSaw(): {Sql, Fail} Result LoanId Refusal := Throw.toResult (() => lend saw "ada" week)

--| Lends, then refuses: nothing of it may be kept.
def lendThenRefuse(): {Sql, Fail} Result LoanId Refusal := Throw.toResult (() =>
  Sql.transaction (() =>
    let _ := lend saw "ada" week
    Throw.throw NoneLeft))

def lockSaw: Text := "select * from \"tools\" where id = $1 for update"

def updateSaw: Text := "update \"tools\" set \"name\" = $1, \"owned\" = $2, \"lent\" = $3 where id = $4"

def insertLoan: Text :=
  "SAVEPOINT clash; insert into \"loans\" (\"tool\", \"member\", \"days\", \"back\", \"note\") values ($1, $2, $3, $4, $5) returning id; RELEASE SAVEPOINT clash"

test "a lending is four writes: the change's own scope and the insert's savepoint travel with the statements" :=
  (Server.stocked.run lendSaw).fst.writes
    == ["hello", "BEGIN; SAVEPOINT s1; ${lockSaw}", updateSaw, "RELEASE SAVEPOINT s1; ${insertLoan}", "COMMIT", "bye"]

test "an error after a completed statement, before ReadyForQuery, is what the statement gave" :=
  let clash: Sql.Error := { code = "23505", constraint = "later", message = "" }
  let talk := Talk.start.hearAll [Complete "INSERT 0 1", Refused clash, Ready Idle]
  talk.error == Some clash ∧ talk.ready == Some Idle

test "a sum of a bigint column is numeric, which no cell holds" :=
  Cell.ofColumn "total" 1700 (Some "7".utf8)
    == Err { code = "row", constraint = "", message = "column total has type number 1700, which has no cell" }

test "an empty statement ends in EmptyQueryResponse, and gives no rows" :=
  let empty := framed "I" []
  (match cutMessage empty with
    | Message (Complete tag) rest => tag == "" ∧ rest.isEmpty
    | _ => False)

test "an error ends one exchange, and the connection is used again" :=
  let (after, outcome, _) := Server.stocked.run (() =>
    let wrong := Sql.ask (Written "selct" [])
    (wrong.isErr, (findTool saw).isSome))
  outcome == Ok (True, True) ∧ after.sessions.length == 1

test "a refusal thrown inside a transaction: rolled back by the next statement, or at the request's end" :=
  let next := Server.stocked.run (() => (lendThenRefuse (), (findTool saw).map (.lent)))
  let rest := Server.stocked.run (() =>
    let outcome := lendThenRefuse ()
    let _ := Sql.step (0, Rest)
    outcome)
  next.snd.fst == Ok (Err NoneLeft, Some 0)
    ∧ next.fst.lent == Ok (Some 0, 0)
    ∧ rest.fst.lent == Ok (Some 0, 0)
    ∧ (rest.fst.writes.drop 4) == ["ROLLBACK", "bye"]

test "a transaction dropped before its first statement sent nothing" :=
  let (after, _, _) :=
    Server.stocked.run (() => (Throw.toResult (() => Sql.transaction (() => Throw.throw NoneLeft)): Result () Refusal))
  after.writes == []

test "a failed statement, its error swallowed, spoils the transaction, which says so" :=
  let (after, outcome, _) := Server.stocked.run (() =>
    Sql.transaction (() =>
      let _ := lendSaw ()
      (Sql.ask (Written "selct" [])).isErr))
  outcome == Err "the transaction wasn't saved: error 25P02" ∧ after.lent == Ok (Some 0, 0)

test "a clash that is handled leaves the transaction usable" :=
  (Server.stocked.gives (() =>
    let (saw', axe) := Sql.transaction (() => (addTool "saw" 1, addTool "axe" 1))
    (saw', axe, (Tools.table.where []).map (.snd.name))))
    == Ok (Err (Taken "name"), Ok (ToolId.of 2), ["saw", "axe"])

test "a scope dropped inside another takes back its own writes, and the outer one is saved" :=
  let (after, outcome, _) := Server.stocked.run (() =>
    Sql.transaction (() =>
      let inner := lendThenRefuse ()
      (inner, addTool "axe" 1)))
  outcome == Ok (Err NoneLeft, Ok (ToolId.of 2))
    ∧ after.lent == Ok (Some 0, 0)
    ∧ after.writes.contains "ROLLBACK TO SAVEPOINT s1"

--| What a lending gives, and what is kept, when its write number `write` (1
--| to 4) meets `trouble`; and how many connections it took.
def troubled (trouble: Trouble) (write: Nat): (Text, Result (Option Nat, Nat) Text, Nat) :=
  let (after, outcome, _) := { Server.stocked | troubles = [(write, trouble)] }.run lendSaw
  let gave := match outcome with
    | Ok answer => if answer.isOk then "lent" else "refused"
    | Err why => why
  (gave, after.lent, after.sessions.length)

test "hung up on before a transaction's first statement, it is sent again; later, nothing is kept" :=
  troubled DropsFirst 1 == ("lent", Ok (Some 1, 1), 2)
    ∧ troubled HalfAnswer 1 == ("lent", Ok (Some 1, 1), 2)
    ∧ troubled DropsFirst 2 == ("the server hung up (08006)", Ok (Some 0, 0), 1)
    ∧ troubled HalfAnswer 3 == ("the server hung up (08006)", Ok (Some 0, 0), 1)

test "hung up on at COMMIT: the same words, saved or not" :=
  let why := "nobody knows whether the transaction was saved: the server hung up (08007)"
  troubled DropsFirst 4 == (why, Ok (Some 0, 0), 1) ∧ troubled DropsAfter 4 == (why, Ok (Some 1, 1), 1)

test "nonsense, silence, and a notice between every two messages" :=
  troubled Garbage 2 == ("a message of type 72 (08006)", Ok (Some 0, 0), 1)
    ∧ troubled Silent 2 == ("no whole answer in 5000 ms (08006)", Ok (Some 0, 0), 1)
    ∧ [1, 2, 3, 4].all (write => troubled Chatter write == ("lent", Ok (Some 1, 1), 1))

test "a write outside a transaction is never sent twice" :=
  let once := (trouble: Trouble) =>
    let (after, outcome, _) := { Server.stocked | troubles = [(1, trouble)] }.run (() => addTool "axe" 1)
    (outcome, after.sessions.length, { after | troubles = [] }.gives (() => (Tools.table.where []).length))
  once DropsFirst == (Err "the server hung up (08007)", 1, Ok 1)
    ∧ once DropsAfter == (Err "the server hung up (08007)", 1, Ok 2)

test "a connection that died while idle is found before anything is sent on it" :=
  let (after, outcome, _) :=
    { Server.stocked | troubles = [(1, ShutsDown)] }.run (() => (addTool "axe" 1, addTool "vice" 1))
  outcome == Ok (Ok (ToolId.of 2), Ok (ToolId.of 3)) ∧ after.sessions.length == 2

test "a connection lost inside a transaction, the error swallowed: what follows isn't run outside it" :=
  let (after, outcome, _) := { Server.stocked | troubles = [(1, ShutsDown)] }.run (() =>
    Sql.transaction (() =>
      let _ := Sql.ask (Select "tools" [])
      let _ := Sql.ask (Insert "tools" [("name", Words "axe"), ("owned", Whole 1), ("lent", Whole 0)])
      (Sql.ask (Insert "tools" [("name", Words "vice"), ("owned", Whole 1), ("lent", Whole 0)])).isOk))
  outcome == Err "the transaction wasn't saved: the connection was lost (08006)"
    ∧ { after | troubles = [] }.gives (() => (Tools.table.where []).length) == Ok 1

test "a password, right and wrong" :=
  { Server.stocked | password = "sesame" }.gives (() => (findTool saw).isSome) == Ok True
    ∧ { Server.stocked | password = "other" }.gives (() => (findTool saw).isSome) == Err "error 28P01"

-- On a script from std whose peer says its lines without waiting to be asked

--| Each connection's peer is the script's next caller.
def Dial.scripted (prog: () → {Dial, Net | e} a): {Net | e} a :=
  handle prog() with
    | return result => result
    | Dial.connect _, resume => resume (Net.accept (Listener.fromNumber 0))

def onScript (steps: List Net.Step): Result Nat Text := Clock.fixed (Instant.ofSeconds 0) (() =>
  (Net.scriptedTimed Net.Faults.none [steps] (() =>
    Dial.scripted (() =>
      Sql.overNet settings (_ => ()) (() =>
        Fail.toResult (() => (Sql.rows (Select "tools" [])).length + (Sql.rows (Select "tools" [])).length))))).fst)

test "a scripted answer has already arrived when the idle connection is looked at, unless it waits" :=
  let hello := Net.Step.Says (Bytes.concat welcome)
  let none :=
    Net.Step.Says
      (Bytes.concat [
        framed "1" [],
        framed "2" [],
        rowDescription [("id", 20)],
        complete "SELECT 0",
        framed "Z" ["I".utf8]
      ])
  onScript [hello, none, none] == Err "can't connect: the service is stopping (08001)"
    ∧ onScript [hello, none, Net.Step.Waits (Duration.ofMillis 1), none] == Ok 0

-- The desk as a service, its callers and its database on one network

def loan (tool days: Nat): List Net.Step := match Http.Request.to Post Paths.loans (tool, { member = "ada", days }) with
  | Some request => [Net.Step.Says request.toBytes]
  | None => []

--| Each request ends by leaving no transaction open.
def outcome (request: Request): {Sql} Http.Outcome :=
  let outcome := Http.outcome respond request
  let _ := Sql.step (0, Rest)
  outcome

--| The first line each caller heard, and what the service printed.
def served (server: Server) (callers: List (List Net.Step)): {Partial} (Server, List Text, List Text) :=
  Clock.fixed (Instant.ofSeconds 0) (() =>
    let (after, ((lines, _), heard)) := State.run server (() =>
      Net.scriptedTimed Net.Faults.none callers (() =>
        Server.overNet (() =>
          Emit.toListIn (() =>
            Fail.toResult (() =>
              Sql.overNet settings (line => Emit.emit line) (() =>
                Http.serveOver
                  {
                    now = () => Clock.now (),
                    elapsed = () => Clock.elapsed (),
                    pause = duration => Clock.pause duration,
                    say = line => Emit.emit line
                  }
                  Net.Interface.Loopback
                  8099
                  {}
                  outcome))))))
    (after, heard.map (caller => (caller.heard.splitOnce "\r\n").map (.fst) |> .getOr ""), lines))

test "over HTTP: lent twice across a restart of the database, none left, no such tool, and a key too big for it" :=
  let (after, heard, lines) := served { Server.stocked | troubles = [(2, Chatter), (4, ShutsDown)] } [
    loan 1 7,
    loan 1 7,
    loan 1 7,
    loan 9 7,
    loan 99999999999999999999 7
  ]
  (heard, after.lent, after.sessions.length, lines)
    == (
      ["HTTP/1.1 201 Created", "HTTP/1.1 201 Created", "HTTP/1.1 409 Conflict", "HTTP/1.1 404 Not Found",
        "HTTP/1.1 500 Internal Server Error"],
      Ok (Some 2, 2),
      2,
      ["listening on 127.0.0.1:8099", "postgres said: 01000, 01000, 01000, 01000, 01000",
        "500 POST /tools/99999999999999999999/loans: error 22003", "stopped"]
    )

-- Part 8: the same program against a real server
--
-- `Net` can't open a connection, so `main` listens on 127.0.0.1:55431 and
-- relay.py joins each connection to a server. real.txt is what it printed, and
-- real-messages.txt the messages.

--| Each connection is the next one the relay makes.
def Dial.relayed (listener: Listener) (prog: () → {Dial, Net | e} a): {Net | e} a :=
  handle prog() with
    | return result => result
    | Dial.connect _, resume => resume (Net.accept listener)

def realSettings: Settings := { settings | within = Duration.ofSeconds 30 }

def schemaSql: List Text := ["drop table if exists loans, tools, later",
  "create table later (n bigint unique deferrable initially deferred)",
  "create table tools (id bigint generated always as identity primary key, name text not null unique, owned bigint not null, lent bigint not null, check (lent <= owned))",
  "create table loans (id bigint generated always as identity primary key, tool bigint not null references tools, member text not null, days integer not null, back boolean not null, note text)",
  "create or replace function chatty(n bigint) returns bigint language plpgsql as $$ begin raise notice 'row %', n; return n; end $$"]

def raw (sql: Text) (values: List Cell): {Sql} Text := match Sql.ask (Written sql values) with
  | Ok rows => "${rows.length} rows"
  | Err error => "${error.code} [${error.constraint}] ${error.message}"

--| A clash handled inside a transaction, an error outside one, and a read:
--| what `realBytes` holds.
def recorded(): {Sql, Fail} Text :=
  let saw' := addTool "saw" 2
  let (again, axe) := Sql.transaction (() => (addTool "saw" 1, addTool "axe" 1))
  let wrong := raw "select $1::bigint / 0" [Whole 1]
  let names := (Tools.table.where []).map (.snd.name)
  let taken := match again with
    | Err (Taken column) => column
    | _ => "?"
  "${saw'.map (.value)} ${taken} ${axe.map (.value)} ${names} ${wrong}"

--| One scenario on a connection of its own, or as many as it needs.
def onReal (listener: Listener) (name: Text) (prog: () → {Sql, Fail, Clock} Text): {IO, Net, Clock} () :=
  let outcome := Dial.relayed listener (() => Sql.overNet realSettings (_ => ()) (() => Fail.toResult prog))
  let told := match outcome with
    | Ok text => text
    | Err why => "failed: ${why}"
  IO.print "${name}: ${told}"

def counts(): {Sql, Fail} Text := "${((findTool saw).map (.lent)).getOr 0} out, ${(Loans.table.where []).length} loans"

def scenarios (listener: Listener): {IO, Net, Clock} () :=
  let real := onReal listener
  real "a plain select" (() => raw "select 1::bigint as one, null::text as nothing" [])
  real "the tables" (() => Text.joinWith (schemaSql.map (sql => raw sql [])) "; ")
  real "the recorded run" recorded
  real "the tables, again" (() => Text.joinWith (schemaSql.map (sql => raw sql [])) "; ")
  real "the five tasks" (() =>
    let made := addTool "saw" 2
    let again := addTool "saw" 5
    let drill := addTool "drill" 1
    let first := Throw.toResult (() => lend saw "ada" week)
    let clashed := Sql.transaction (() => (addTool "saw" 1, addTool "axe" 1))
    let none := Throw.toResult (() => lend (ToolId.of 9) "grace" week)
    let taken := match again with
      | Err (Taken column) => column
      | _ => "?"
    "${made.isOk} ${taken} ${drill.map (.value)} ${first.map (.value)} ${clashed.fst.isErr} ${clashed.snd.map (.value)} ${none.isErr}, ${onLoan.map (.toolName)}, ${counts ()}")
  real "a missing reference" (() =>
    match Loans.table.insert { tool = ToolId.of 99, member = "ada", days = week, back = False, note = None } with
      | Err (Missing column) => column
      | _ => "?")
  real "a refusal inside a transaction" (() => (let r := lendThenRefuse (); "${r.isErr}, ${counts ()}"))
  real "a scope dropped inside another" (() =>
    let kept := Sql.transaction (() => (let _ := lendThenRefuse (); (addTool "vice" 1).isOk))
    "${kept}, ${counts ()}")
  real "errors outside a transaction" (() =>
    Text.joinWith
      [
        raw "selct" [],
        raw "select * from nowhere" [],
        raw "select $1::bigint / 0" [Whole 1],
        raw "insert into tools (name, owned, lent) values ($1, $2, $3)" [Null, Whole 1, Whole 0],
        raw "insert into tools (name, owned, lent) values ($1, $2, $3)" [Words "bad", Whole 1, Whole 2],
        raw "insert into tools (name, owned, lent) values ($1, $2, $3)" [Words "saw", Whole 1, Whole 0],
        raw "insert into loans (tool, member, days, back) values (99, 'ada', 7, false)" [],
        raw "select * from tools where id = $1" [Whole 99999999999999999999],
        raw "select * from tools where id = $1" [Words "one"],
        raw "insert into loans (tool, member, days, back) values (1, 'ada', $1, false)" [Whole 3000000000],
        raw "select * from tools where name = $1" [Words "a\u{0}b"],
        raw "select 1; select 2" [],
        raw "select sum(owned) as total from tools" [],
        raw "select count(*) as total, now() as at from tools" [],
        raw "" [],
        counts ()
      ]
      "\n    ")
  real "an error inside a transaction, swallowed" (() =>
    Sql.transaction (() =>
      let _ := lendSaw ()
      let wrong := raw "select * from nowhere" []
      let after := raw "select 1::bigint as one" []
      "${wrong}; ${after}"))
  real "after it" counts
  real "COMMIT in a failed block" (() =>
    Text.joinWith [raw "BEGIN" [], raw "selct" [], raw "COMMIT" [], raw "select 1::bigint as one" []] "; ")
  real "a constraint checked at the end" (() =>
    let once := raw "insert into later values (1)" []
    let twice := raw "insert into later values (1)" []
    let inside := Fail.toResult (() => Sql.transaction (() => raw "insert into later values (1)" []))
    "${once}; ${twice}; ${inside}; ${raw "select n from later" []}")
  real "null filters" (() =>
    "${raw "select * from loans where note = $1" [Null]}, ${raw "select * from loans where note is null" []}, ${(Loans.table.where [Loans.table.on "note" (Is Null)]).length}")
  real "a notice between rows" (() => raw "select chatty(id) as id from tools" [])
  real "stopped (fast) in a transaction" (() =>
    Sql.transaction (() =>
      let _ := lendSaw ()
      let _ := raw "select 'stop the server (fast)'" []
      Clock.pause (Duration.ofSeconds 8)
      raw "select 1::bigint as one" []))
  real "after it" counts
  real "stopped (immediate) in a transaction" (() =>
    Sql.transaction (() =>
      let _ := lendSaw ()
      let _ := raw "select 'stop the server (immediate)'" []
      Clock.pause (Duration.ofSeconds 8)
      raw "select 1::bigint as one" []))
  real "after it" counts

--| The bytes of `recorded` against PostgreSQL 18.7, 24 December 2026: each
--| write, and all the server answered to it, in hexadecimal.
def realBytes: List (Text, Text) := [
  (
    "000000510003000075736572006465736b006461746162617365006465736b00636c69656e745f656e636f64696e67005554463800446174655374796c650049534f0054696d655a6f6e65005554430000",
    "5200000008000000005300000017696e5f686f745f7374616e646279006f6666005300000019696e74656765725f6461746574696d6573006f6e00530000001154696d655a6f6e650055544300530000001b496e74657276616c5374796c6500706f7374677265730053000000207365617263685f7061746800222475736572222c207075626c696300530000001569735f737570657275736572006f66660053000000166170706c69636174696f6e5f6e616d650000530000002664656661756c745f7472616e73616374696f6e5f726561645f6f6e6c79006f666600530000001a736372616d5f697465726174696f6e730034303936005300000017446174655374796c650049534f2c204d44590053000000237374616e646172645f636f6e666f726d696e675f737472696e6773006f6e00530000001f73657373696f6e5f617574686f72697a6174696f6e006465736b005300000019636c69656e745f656e636f64696e6700555446380053000000187365727665725f76657273696f6e0031382e370053000000197365727665725f656e636f64696e670055544638004b0000000c000046b51e07db055a0000000549"
  ),
  (
    "500000005600696e7365727420696e746f2022746f6f6c73222028226e616d65222c20226f776e6564222c20226c656e7422292076616c756573202824312c2024322c202433292072657475726e696e67206964000000420000001d0000000000030000000373617700000001320000000130000044000000065000450000000900000000005300000004",
    "31000000043200000004540000001b00016964000000402b0001000000140008ffffffff0000440000000b00010000000131430000000f494e5345525420302031005a0000000549"
  ),
  (
    "500000000d00424547494e000000420000000c0000000000000000440000000650004500000009000000000050000000170053415645504f494e5420636c617368000000420000000c00000000000000004400000006500045000000090000000000500000005600696e7365727420696e746f2022746f6f6c73222028226e616d65222c20226f776e6564222c20226c656e7422292076616c756573202824312c2024322c202433292072657475726e696e67206964000000420000001d000000000003000000037361770000000131000000013000004400000006500045000000090000000000500000001f0052454c454153452053415645504f494e5420636c617368000000420000000c000000000000000044000000065000450000000900000000005300000004",
    "310000000432000000046e00000004430000000a424547494e00310000000432000000046e00000004430000000e53415645504f494e540031000000043200000004540000001b00016964000000402b0001000000140008ffffffff000045000000c0534552524f5200564552524f5200433233353035004d6475706c6963617465206b65792076616c75652076696f6c6174657320756e6971756520636f6e73747261696e742022746f6f6c735f6e616d655f6b65792200444b657920286e616d65293d287361772920616c7265616479206578697374732e00737075626c69630074746f6f6c73006e746f6f6c735f6e616d655f6b657900466e6274696e736572742e63004c36373300525f62745f636865636b5f756e6971756500005a0000000545"
  ),
  (
    "500000002300524f4c4c4241434b20544f2053415645504f494e5420636c617368000000420000000c00000000000000004400000006500045000000090000000000500000001f0052454c454153452053415645504f494e5420636c617368000000420000000c000000000000000044000000065000450000000900000000005300000004",
    "310000000432000000046e00000004430000000d524f4c4c4241434b00310000000432000000046e00000004430000000c52454c45415345005a0000000554"
  ),
  (
    "50000000170053415645504f494e5420636c617368000000420000000c00000000000000004400000006500045000000090000000000500000005600696e7365727420696e746f2022746f6f6c73222028226e616d65222c20226f776e6564222c20226c656e7422292076616c756573202824312c2024322c202433292072657475726e696e67206964000000420000001d000000000003000000036178650000000131000000013000004400000006500045000000090000000000500000001f0052454c454153452053415645504f494e5420636c617368000000420000000c000000000000000044000000065000450000000900000000005300000004",
    "310000000432000000046e00000004430000000e53415645504f494e540031000000043200000004540000001b00016964000000402b0001000000140008ffffffff0000440000000b00010000000133430000000f494e534552542030203100310000000432000000046e00000004430000000c52454c45415345005a0000000554"
  ),
  (
    "500000000e00434f4d4d4954000000420000000c000000000000000044000000065000450000000900000000005300000004",
    "310000000432000000046e00000004430000000b434f4d4d4954005a0000000549"
  ),
  (
    "500000001d0073656c6563742024313a3a626967696e74202f203000000042000000110000000000010000000131000044000000065000450000000900000000005300000004",
    "31000000044500000043534552524f5200564552524f5200433232303132004d6469766973696f6e206279207a65726f0046696e74382e63004c3937320052696e74383464697600005a0000000549"
  ),
  (
    "50000000290073656c656374202a2066726f6d2022746f6f6c7322206f72646572206279206964000000420000000c000000000000000044000000065000450000000900000000005300000004",
    "31000000043200000004540000006100046964000000402b0001000000140008ffffffff00006e616d65000000402b000200000019ffffffffffff00006f776e6564000000402b0003000000140008ffffffff00006c656e74000000402b0004000000140008ffffffff0000440000001c000400000001310000000373617700000001320000000130440000001c000400000001330000000361786500000001310000000130430000000d53454c4543542032005a0000000549"
  ),
  ("5800000004", "")
]

def fromHex (hex: Text): Bytes :=
  Bytes.fromNats ((hex.chunksOf 2).map (pair => (pair.utf8.toNatHex (maxDigits := 2)).getOr 0))

test "a real server's bytes, played back in pieces: the same answers, to the same bytes as were sent" :=
  [3, 65536].all (size =>
    let script := [
      realBytes.map ((sent, answered) =>
        ({ hears = fromHex sent, does = Net.Step.inPieces size (fromHex answered) }: Net.Exchange))
    ]
    Clock.fixed (Instant.ofSeconds 0) (() =>
      Net.expecting script (() => Dial.scripted (() => Sql.overNet settings (_ => ()) (() => Fail.toResult recorded))))
      == (Ok "Ok 1 name Ok 3 [\"saw\", \"axe\"] 22012 [] division by zero", []))

def main(): {IO} () := Net.real (() =>
  Clock.real (() =>
    match Net.listen (Net.Interface.Loopback, 55431) with
      | Err error => IO.print (Http.Serve.why error)
      | Ok listening => scenarios listening.listener))
