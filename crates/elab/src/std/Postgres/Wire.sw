import Postgres.Frontend (Startup, Password, SaslInitial, SaslResponse, Bind, Describe, Execute, Sync, Flush, Terminate)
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
import Postgres.Status (Idle, InTransaction, FailedTransaction)
import Postgres.Cut (Short, Whole, Broken)
import Postgres.Broken (UnknownType, BadLength, Malformed)
import Postgres.Reading (More, Message, Refused)

--| PostgreSQL's wire protocol (version 3.0) as bytes: writing what a
--| client sends, and reading what a server answers. No network is in it:
--| a connection's bytes go in as [`Bytes`] and come out as `Bytes`.
--|
--|   import Std (Bytes, Postgres)
--|   import Std.Postgres.Backend (ReadyForQuery)
--|   import Std.Postgres.Reading (Message)
--|   import Std.Postgres.Status (Idle)
--|
--|   test "a server's ReadyForQuery, arriving in two pieces" :=
--|     let reader := Postgres.Reader.start.feed (Bytes.fromNats [90, 0, 0]) |> .feed (Bytes.fromNats [0, 5, 73])
--|     match reader.next.fst with
--|       | Message (ReadyForQuery Idle) => True
--|       | _ => False
--|
--| The server is not trusted to behave. A message of a type this client
--| doesn't speak, a length under four or over the limit
--| ([`Postgres.Limits`]), and a body that breaks its type's layout are each
--| refused at once ([`Postgres.Broken`]), never waited on; a refusal's
--| text names the message's type and length and none of its content. A
--| name or statement the client sends can't hold a zero byte, which would
--| end it early and let the rest be read as something else
--| ([`Postgres.Frontend.toBytes`] is `None` for one).
--|
--| Every value travels as text, the statement and portal are the unnamed
--| ones, and parameter types are left to the server.
-- docs/proposals/postgres.md §3 is the design; the message layouts are
-- postgresql.org/docs/current/protocol-message-formats.html.

-- Numbers and strings

--| `n` in `width` bytes, most significant first; the low `width` bytes of
--| a number that needs more.
def Postgres.Wire.bigEndian: (width: Nat) → (n: Nat) → List Nat
  | Zero, _ => []
  | Succ fewer, n => Postgres.Wire.bigEndian fewer (n / 256) ++ [n % 256]

--| `n` as `width` bytes, most significant first.
def Postgres.Wire.number (width n: Nat): Bytes := Bytes.fromNats (Postgres.Wire.bigEndian width n)

--| `n` as four bytes: the protocol's Int32, read as unsigned.
def Postgres.Wire.int32 (n: Nat): Bytes := Postgres.Wire.number 4 n

--| `n` as two bytes: the protocol's Int16, read as unsigned.
def Postgres.Wire.int16 (n: Nat): Bytes := Postgres.Wire.number 2 n

--| The number whose bytes these are, most significant first.
def Postgres.Wire.toNumber (bytes: Bytes): Nat := bytes.foldLeft 0 (sofar byte => sofar * 256 + byte.value)

--| One zero byte: what ends a String.
def Postgres.Wire.zero: Bytes := Bytes.fromNats [0]

--| The protocol's String: the text's bytes, then a zero. `None` for a
--| text holding a zero byte, which would end it early.
def Postgres.Wire.string (text: Text): Option Bytes :=
  if text.utf8.contains Postgres.Wire.zero then None else Some (text.utf8.append Postgres.Wire.zero)

--| The bytes before the first zero, as text, and what follows the zero.
--| `None` with no zero, or bytes before it that aren't UTF-8.
def Postgres.Wire.cutString (bytes: Bytes): Option (Text, Bytes) :=
  (bytes.find 0 Postgres.Wire.zero).flatMap (at => (bytes.take at).toText.map (text => (text, bytes.drop (at + 1))))

--| A message: its type byte, its length (which counts itself and not the
--| type byte), and its body.
def Postgres.Wire.framed (tag: Nat) (body: Bytes): Bytes :=
  Bytes.concat [Postgres.Wire.number 1 tag, Postgres.Wire.int32 (body.length + 4), body]

-- What the client sends

--| A message from the client. The statement and the portal are always
--| the unnamed ones.
type Postgres.Frontend =
  | Startup (settings: List (Text, Text)) -- `user` is required; `database` defaults to it
  | Password (password: Secret) -- the answer to a request for a cleartext password
  | SaslInitial (mechanism: Text) (response: Bytes) -- SCRAM's first message
  | SaslResponse (response: Bytes) -- SCRAM's later messages
  | Parse (sql: Text) -- one statement, its parameters `$1`, `$2`, … typed by the server
  | Bind (values: List (Option Bytes)) -- each value as text, `None` for null
  | Describe -- asks for the portal's columns
  | Execute -- runs the portal to its end
  | Sync -- ends the write: the server answers ReadyForQuery, and commits outside a transaction
  | Flush -- asks for what the server has ready, and is given no answer of its own
  | Terminate

--| The largest message the server accepts: a gigabyte less one.
def Postgres.Wire.longestSent: Nat := 1073741823

--| A parameter's value: its length and its bytes, or a length of -1 for
--| null.
def Postgres.Wire.parameter: Option Bytes → Bytes
  | None => Postgres.Wire.int32 4294967295
  | Some value => (Postgres.Wire.int32 value.length).append value

--| Each setting as two Strings. `None` for a name or value holding a
--| zero byte, and for an empty name, which is what ends the list.
def Postgres.Wire.settings: (settings: List (Text, Text)) → Option (List Bytes)
  | [] => Some []
  | [(name, value), ..rest] =>
    match Postgres.Wire.string name, Postgres.Wire.string value, Postgres.Wire.settings rest with
      | Some key, Some setting, Some others => if name == "" then None else Some [key, setting, ..others]
      | _, _, _ => None

--| The message's bytes before its size is checked.
def Postgres.Frontend.written: Postgres.Frontend → Option Bytes
  | Startup settings => (Postgres.Wire.settings settings).map (pairs =>
    let body := Bytes.concat ([Postgres.Wire.int32 196608] ++ pairs ++ [Postgres.Wire.zero])
    (Postgres.Wire.int32 (body.length + 4)).append body)
  | Password password => (Postgres.Wire.string password.reveal).map (Postgres.Wire.framed 112)
  | SaslInitial mechanism response => (Postgres.Wire.string mechanism).map (name =>
    Postgres.Wire.framed 112 (Bytes.concat [name, Postgres.Wire.int32 response.length, response]))
  | SaslResponse response => Some (Postgres.Wire.framed 112 response)
  | Postgres.Frontend.Parse sql => (Postgres.Wire.string sql).map (text =>
    Postgres.Wire.framed 80 (Bytes.concat [Postgres.Wire.zero, text, Postgres.Wire.int16 0]))
  | Bind values =>
    if 65535 < values.length then None
    else
      Some
        (Postgres.Wire.framed 66
          (Bytes.concat
            ([Postgres.Wire.zero, Postgres.Wire.zero, Postgres.Wire.int16 0, Postgres.Wire.int16 values.length]
              ++ values.map Postgres.Wire.parameter
              ++ [Postgres.Wire.int16 0])))
  | Describe => Some (Postgres.Wire.framed 68 (Bytes.fromNats [80, 0]))
  | Execute => Some (Postgres.Wire.framed 69 (Postgres.Wire.zero.append (Postgres.Wire.int32 0)))
  | Sync => Some (Postgres.Wire.framed 83 Bytes.empty)
  | Flush => Some (Postgres.Wire.framed 72 Bytes.empty)
  | Terminate => Some (Postgres.Wire.framed 88 Bytes.empty)

--| The message as bytes, or `None` for one the protocol can't carry: a
--| name, setting, password or statement holding a zero byte (the server
--| would read it as ending there, and the rest as something else), a
--| setting with no name, over 65,535 values, or a message of a gigabyte
--| or more.
def Postgres.Frontend.toBytes (message: Postgres.Frontend): Option Bytes :=
  message.written.filter (.length ≤ Postgres.Wire.longestSent)

--| The start-up message for `user` and `database`, asking for what this
--| client relies on: text as UTF-8, dates in ISO form, and times in UTC.
def Postgres.Frontend.startup (user database: Text): Postgres.Frontend := Startup [
  ("user", user),
  ("database", database),
  ("client_encoding", "UTF8"),
  ("DateStyle", "ISO"),
  ("TimeZone", "UTC")
]

-- What the server answers

--| Whether the connection is in a transaction, as the server says with
--| each ReadyForQuery: the client's one source of truth about it. The
--| three are different constructors and nothing converts one to a `Bool`,
--| so a caller can't take a failed transaction for an open one.
type Postgres.Status =
  | Idle -- no transaction is open: each statement is saved at its Sync
  | InTransaction -- a transaction is open and can be committed
  | FailedTransaction -- a statement in the transaction failed: only rolling back is accepted

--| `idle`, `in a transaction` or `in a failed transaction`.
def Postgres.Status.describe: Postgres.Status → Text
  | Idle => "idle"
  | InTransaction => "in a transaction"
  | FailedTransaction => "in a failed transaction"

--| What the server said was wrong, or (as a notice) worth saying. The
--| code is the five-character SQLSTATE, which is what a program branches
--| on: `23505` is a unique value taken. `table`, `column` and
--| `constraint` are the names the server gives for the errors that have
--| them: a broken constraint names itself and its table, a refused null
--| its column. `position` is where in the statement's text the error was
--| found, in characters from 1, for the errors that have a place there.
--|
--| The server's sentences are [`Secret`]s, since they quote values: the
--| detail of a clash is `Key (name)=(saw) already exists.`, and the
--| message of an out-of-range number holds the number. So an error
--| printed whole, or [described](Postgres.Error.describe), shows no row's
--| content; reading a sentence takes a `reveal`.
type Postgres.Error = {
  severity: Text,
  code: Text,
  message: Secret,
  detail: Option Secret,
  hint: Option Secret,
  schema: Option Text,
  table: Option Text,
  column: Option Text,
  constraint: Option Text,
  position: Option Nat
}

--| The error in a line that is safe to log: its code, and the constraint
--| if one is named. `error 23505 (tools_name_key)`.
def Postgres.Error.describe (error: Postgres.Error): Text := match error.constraint with
  | Some constraint => "error ${error.code} (${constraint})"
  | None => "error ${error.code}"

--| An error from its fields, each a code byte and a text
--| (postgresql.org/docs/current/protocol-error-fields.html). `None`
--| without a code (`C`) or a message (`M`), which are always sent.
def Postgres.Error.ofFields (fields: List (Nat, Text)): Option Postgres.Error :=
  match fields.lookup 67, fields.lookup 77 with
    | Some code, Some message =>
      Some {
        severity = ((fields.lookup 86).orElse (fields.lookup 83)).getOr "",
        code,
        message = Secret.of message,
        detail = (fields.lookup 68).map Secret.of,
        hint = (fields.lookup 72).map Secret.of,
        schema = fields.lookup 115,
        table = fields.lookup 116,
        column = fields.lookup 99,
        constraint = fields.lookup 110,
        position = (fields.lookup 80).flatMap .toNat
      }
    | _, _ => None

--| What the server asks for at sign-in.
type Postgres.Auth =
  | Accepted -- signed in
  | Cleartext -- send the password as it is
  | Sasl (mechanisms: List Text) -- choose one, such as `SCRAM-SHA-256`
  | SaslContinue (data: Bytes)
  | SaslFinal (data: Bytes)
  | Unsupported (method: Nat) -- a method this client doesn't speak: 5 is MD5

--| A column of an answer: its name, and its type's number in the
--| server's catalogue (20 is `bigint`, 25 `text`, 16 `boolean`).
type Postgres.Column = { name: Text, typeNumber: Nat }

--| A message from the server.
type Postgres.Backend =
  | Authentication (request: Postgres.Auth)
  | ParameterStatus (name value: Text) -- a setting's value, at the start and whenever it changes
  | BackendKeyData (process: Nat) (key: Bytes) -- what a cancel request would quote
  | ParseComplete
  | BindComplete
  | NoData -- the statement gives no rows
  | RowDescription (columns: List Postgres.Column)
  | DataRow (values: List (Option Bytes)) -- each value as text, `None` for null
  | CommandComplete (tag: Text) -- such as `SELECT 3` or `INSERT 0 1`
  | EmptyQuery -- in CommandComplete's place, for a statement with nothing in it
  | ErrorResponse (error: Postgres.Error)
  | NoticeResponse (notice: Postgres.Error) -- can arrive between any two messages
  | Notification -- from `LISTEN`, which this client doesn't use; its content is dropped
  | ReadyForQuery (status: Postgres.Status) -- the server has finished answering

--| `count` values, each a length and its bytes or a length of -1 for
--| null, and nothing after them; newest first onto `values`.
@[tailrec]
def Postgres.Wire.values: (count: Nat) → (values: List (Option Bytes)) → (bytes: Bytes) → Option (List (Option Bytes))
  | Zero, values, bytes => if bytes.isEmpty then Some values.reverse else None
  | Succ fewer, values, bytes =>
    let length := Postgres.Wire.toNumber (bytes.take 4)
    let after := bytes.drop 4
    if bytes.length < 4 then None
    else if length == 4294967295 then Postgres.Wire.values fewer [None, ..values] after
    else if after.length < length then None
    else Postgres.Wire.values fewer [Some (after.take length), ..values] (after.drop length)

--| `count` columns, and nothing after them; newest first onto `columns`.
--| Each is a name, then 18 bytes of which the seventh to tenth are the
--| type's number and the last two the format, which must be 0, text: a
--| binary value read as text would be nonsense.
@[tailrec]
def Postgres.Wire.columns: (count: Nat)
      → (columns: List Postgres.Column)
      → (bytes: Bytes)
      → Option (List Postgres.Column)
  | Zero, columns, bytes => if bytes.isEmpty then Some columns.reverse else None
  | Succ fewer, columns, bytes =>
    match Postgres.Wire.cutString bytes with
      | None => None
      | Some (name, after) =>
        if after.length < 18 ∨ Postgres.Wire.toNumber (after.slice 16 18) ≠ 0 then None
        else
          Postgres.Wire.columns fewer
            [{ name, typeNumber = Postgres.Wire.toNumber (after.slice 6 10) }, ..columns]
            (after.drop 18)

--| An error's fields: a code byte and a String each, ended by a zero
--| with nothing after it; newest first onto `fields`.
@[tailrec]
def Postgres.Wire.fields: (fuel: Nat) → (fields: List (Nat, Text)) → (bytes: Bytes) → Option (List (Nat, Text))
  | Zero, _, _ => None
  | Succ fuel, fields, bytes =>
    match bytes.uncons with
      | None => None
      | Some (code, after) =>
        if code.value == 0 then (if after.isEmpty then Some fields.reverse else None)
        else
          match Postgres.Wire.cutString after with
            | None => None
            | Some (text, rest) => Postgres.Wire.fields fuel [(code.value, text), ..fields] rest

--| The error a body's fields make.
def Postgres.Wire.error (body: Bytes): Option Postgres.Error :=
  (Postgres.Wire.fields (body.length + 1) [] body).flatMap Postgres.Error.ofFields

--| Strings up to an empty one, with nothing after it; newest first onto
--| `names`.
@[tailrec]
def Postgres.Wire.names: (fuel: Nat) → (names: List Text) → (bytes: Bytes) → Option (List Text)
  | Zero, _, _ => None
  | Succ fuel, names, bytes =>
    match Postgres.Wire.cutString bytes with
      | None => None
      | Some (name, rest) =>
        if name == "" then (if rest.isEmpty then Some names.reverse else None)
        else Postgres.Wire.names fuel [name, ..names] rest

--| What an Authentication message asks, from its body.
def Postgres.Auth.decode (body: Bytes): Option Postgres.Auth :=
  let data := body.drop 4
  if body.length < 4 then None
  else
    match Postgres.Wire.toNumber (body.take 4) with
      | 0 => if data.isEmpty then Some Accepted else None
      | 3 => if data.isEmpty then Some Cleartext else None
      | 10 => (Postgres.Wire.names (data.length + 1) [] data).map Sasl
      | 11 => Some (SaslContinue data)
      | 12 => Some (SaslFinal data)
      | method => Some (Unsupported method)

--| A message from its type byte and its body. `None` for a body that
--| breaks its type's layout, or a type this client doesn't speak (COPY's
--| among them).
def Postgres.Backend.decode (tag: Nat) (body: Bytes): Option Postgres.Backend := match tag with
  | 82 => (Postgres.Auth.decode body).map Authentication
  | 83 => (Postgres.Wire.cutString body).flatMap ((name, after) =>
    (Postgres.Wire.cutString after).flatMap ((value, rest) =>
      if rest.isEmpty then Some (ParameterStatus name value) else None))
  | 75 => if body.length < 8 then None else Some (BackendKeyData (Postgres.Wire.toNumber (body.take 4)) (body.drop 4))
  | 49 => if body.isEmpty then Some ParseComplete else None
  | 50 => if body.isEmpty then Some BindComplete else None
  | 110 => if body.isEmpty then Some NoData else None
  | 84 =>
    if body.length < 2 then None
    else (Postgres.Wire.columns (Postgres.Wire.toNumber (body.take 2)) [] (body.drop 2)).map RowDescription
  | 68 =>
    if body.length < 2 then None
    else (Postgres.Wire.values (Postgres.Wire.toNumber (body.take 2)) [] (body.drop 2)).map DataRow
  | 67 =>
    (Postgres.Wire.cutString body).flatMap ((word, rest) => if rest.isEmpty then Some (CommandComplete word) else None)
  | 73 => if body.isEmpty then Some EmptyQuery else None
  | 69 => (Postgres.Wire.error body).map ErrorResponse
  | 78 => (Postgres.Wire.error body).map NoticeResponse
  | 65 => Some Notification
  | 90 =>
    body.toNats
      |> match some
        | [73] => ReadyForQuery Idle
        | [84] => ReadyForQuery InTransaction
        | [69] => ReadyForQuery FailedTransaction
  | _ => None

-- Reading

--| The most a server's message may claim to hold, in bytes, counting its
--| length field: `row` for a DataRow, `message` for any other. A longer
--| one is refused when its length arrives, before its body is waited for.
type Postgres.Limits = { message: Nat := 1048576, row: Nat := 67108864 }

--| 1 MiB a message, and 64 MiB a row.
def Postgres.Limits.default: Postgres.Limits := {}

--| Whether a server's message has this type byte: `R`, `S`, `K`, `1`,
--| `2`, `n`, `T`, `D`, `C`, `I`, `E`, `N`, `A` or `Z`.
def Postgres.Wire.isKnown (tag: Nat): Bool := tag ∈ [82, 83, 75, 49, 50, 110, 84, 68, 67, 73, 69, 78, 65, 90]

--| The most a message of this type may hold.
def Postgres.Limits.of (limits: Postgres.Limits) (tag: Nat): Nat := if tag == 68 then limits.row else limits.message

--| Why what the server sent can't be read. Each means the connection is
--| no longer in step with the protocol (or never spoke it) and is to be
--| closed. None carries any of the message's content.
type Postgres.Broken =
  | UnknownType (tag: Nat) -- a message type this client doesn't speak
  | BadLength (tag length: Nat) -- a length under four, or over the limit for its type
  | Malformed (tag: Nat) -- a body that breaks its type's layout

--| The reason in a sentence, safe to log.
def Postgres.Broken.describe: Postgres.Broken → Text
  | UnknownType tag => "a message of unknown type ${tag}"
  | BadLength tag length => "a message of type ${tag} claiming ${length} bytes"
  | Malformed tag => "a message of type ${tag} that breaks its layout"

--| What the bytes so far begin with: not yet a whole message (and how
--| many bytes there must be before it is worth looking again), a message's
--| type and body with the bytes after it, or nonsense.
type Postgres.Cut =
  | Short (need: Nat)
  | Whole (tag: Nat) (body: Bytes) (rest: Bytes)
  | Broken (why: Postgres.Broken)

--| Cuts the first message off `bytes`, without reading its body. An
--| unknown type is refused on its first byte and a bad length on its
--| fifth, so nonsense is never waited on.
def Postgres.Wire.cut (limits: Postgres.Limits) (bytes: Bytes): Postgres.Cut :=
  if bytes.length < 1 then Short 1
  else
    let tag := Postgres.Wire.toNumber (bytes.take 1)
    if ¬Postgres.Wire.isKnown tag then Broken (UnknownType tag)
    else if bytes.length < 5 then Short 5
    else
      let length := Postgres.Wire.toNumber (bytes.slice 1 5)
      if length < 4 ∨ limits.of tag < length then Broken (BadLength tag length)
      else if bytes.length < length + 1 then Short (length + 1)
      else Whole tag (bytes.slice 5 (length + 1)) (bytes.drop (length + 1))

--| What the bytes so far hold: not yet a whole message, a message, or
--| nonsense.
type Postgres.Reading =
  | More
  | Message (message: Postgres.Backend)
  | Refused (why: Postgres.Broken)

--| The reading a cut gives, and the bytes left after it.
def Postgres.Wire.reading (bytes: Bytes): Postgres.Cut → (Postgres.Reading, Bytes)
  | Short _ => (More, bytes)
  | Broken why => (Refused why, bytes)
  | Whole tag body rest =>
    match Postgres.Backend.decode tag body with
      | Some message => (Message message, rest)
      | None => (Refused (Malformed tag), bytes)

--| Reads the first message in `bytes`, giving it with the bytes after
--| it. With `More` or `Refused`, the bytes come back whole.
def Postgres.read (bytes: Bytes) (limits: Postgres.Limits := Postgres.Limits.default): (Postgres.Reading, Bytes) :=
  Postgres.Wire.reading bytes (Postgres.Wire.cut limits bytes)

--| Where the reading of one connection has got to. It performs nothing:
--| whoever owns the connection feeds it what arrives and asks it for the
--| next message.
--|
--| However the bytes are cut into pieces, it gives the messages
--| [`Postgres.read`] gives of them joined ([`Postgres.Reader.nextAgrees`]),
--| and a message is the same whether it is asked for as soon as it is
--| whole or after more has come ([`Postgres.readAppend`]).
--| It joins what it holds only when the bytes a message needs have all
--| arrived, so a long row arriving in small pieces is copied once, not
--| once a piece.
type Postgres.Reader = {
  limits: Postgres.Limits,
  held: Bytes,
  pieces: List Bytes, -- arrived after `held`, newest first
  size: Nat, -- the bytes in `held` and `pieces`
  need: Nat, -- no message is whole with fewer bytes than this
  refused: Option Postgres.Broken
}

--| A reader that has been fed nothing.
def Postgres.Reader.start (limits: Postgres.Limits := Postgres.Limits.default): Postgres.Reader :=
  { limits, held = Bytes.empty, pieces = [], size = 0, need = 1, refused = None }

--| The reader after these bytes arrived. One that has refused keeps
--| nothing more.
def Postgres.Reader.feed (reader: Postgres.Reader) (bytes: Bytes): Postgres.Reader := match reader.refused with
  | Some _ => reader
  | None => { reader | pieces = [bytes, ..reader.pieces], size = reader.size + bytes.length }

--| The bytes the reader holds and hasn't given as a message, in the
--| order they arrived.
def Postgres.Reader.joined (reader: Postgres.Reader): Bytes := match reader.pieces with
  | [] => reader.held
  | pieces => Bytes.concat [reader.held, ..pieces.reverse]

--| What a reader holding exactly `joined` gives next, having looked at
--| it: the first message in it, and the reader for the bytes after.
def Postgres.Reader.look (reader: Postgres.Reader) (joined: Bytes): (Postgres.Reading, Postgres.Reader) :=
  match Postgres.Wire.cut reader.limits joined with
    | Short need => (More, { reader | held = joined, pieces = [], need })
    | Broken why => (Refused why, { reader | held = Bytes.empty, pieces = [], size = 0, refused = Some why })
    | Whole tag body rest =>
      match Postgres.Backend.decode tag body with
        | Some message => (Message message, { reader | held = rest, pieces = [], size = rest.length, need = 1 })
        | None => (
          Refused (Malformed tag),
          { reader | held = Bytes.empty, pieces = [], size = 0, refused = Some (Malformed tag) }
        )

--| The next message, and the reader after it. `More` means to feed it
--| and ask again; once `Refused`, it is refused for good.
def Postgres.Reader.next (reader: Postgres.Reader): (Postgres.Reading, Postgres.Reader) := match reader.refused with
  | Some why => (Refused why, reader)
  | None => if reader.size < reader.need then (More, reader) else reader.look reader.joined

--| Whether the reader holds no part of a message: a connection that ends
--| now ended between messages.
def Postgres.Reader.isIdle (reader: Postgres.Reader): Bool := reader.size == 0 ∧ reader.refused.isNone

--| Up to `fuel` messages from the reader, newest first onto `messages`.
@[tailrec]
def Postgres.Reader.takeOnto (reader: Postgres.Reader) (messages: List Postgres.Backend):
    (fuel: Nat) → (List Postgres.Backend, Postgres.Reader)
  | Zero => (messages.reverse, reader)
  | Succ fuel =>
    match reader.next with
      | (Message message, after) => Postgres.Reader.takeOnto after [message, ..messages] fuel
      | (_, after) => (messages.reverse, after)

--| Every whole message the reader holds, in order, and the reader after
--| them: waiting for more (`refused` is `None`), or refused.
def Postgres.Reader.takeAll (reader: Postgres.Reader): (List Postgres.Backend, Postgres.Reader) :=
  Postgres.Reader.takeOnto reader [] (reader.size + 1)
