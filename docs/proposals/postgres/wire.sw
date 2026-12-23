-- Experiment for postgres.md, §3: a handful of the Postgres wire protocol's
-- messages (version 3.0), written and read as bytes, with the frame's round
-- trip proved. Bytes are a `List Nat` here, since std has no byte string yet,
-- and names on the wire stay bytes, since std has no UTF-8 decoder. The
-- layouts are the documentation's "Message Formats" page; it prints no byte
-- dumps, so each test's bytes are assembled by hand from its tables.
namespace Wire

import Std (Char, Eq, IO, List, Nat, Option, Text)

-- Numbers: big-endian, as the protocol has them

--| The last `width` base-256 digits of `n`, most significant first.
def bigEndian: (width: Nat) → (n: Nat) → List Nat
  | Zero, _ => []
  | Succ fewer, n => bigEndian fewer (n / 256) ++ [n % 256]

--| The number whose base-256 digits these are, most significant first.
def bigEndianValue (bytes: List Nat): Nat := bytes.foldLeft 0 (sofar byte => sofar * 256 + byte)

--| A text as its UTF-8 bytes.
def utf8 (text: Text): List Nat := text.toList.flatMap Char.utf8

--| A text as the protocol's String: its bytes, then a zero.
def cstring (text: Text): List Nat := utf8 text ++ [0]

-- Frames: every message after the first is a type byte, a length that counts
-- itself and the body but not the type byte, then the body

type Frame = { tag: Nat, body: List Nat }

def Frame.encode (frame: Frame): List Nat := [frame.tag, ..bigEndian 4 (frame.body.length + 4)] ++ frame.body

--| A frame's body cut from what follows the header, given the header's
--| length field.
def Frame.split (tag length: Nat) (more: List Nat): Option (Frame, List Nat) :=
  if length < 4 then None
  else if more.length < length - 4 then None
  else Some ({ tag, body = more.take (length - 4) }, more.drop (length - 4))

--| The first frame of the input and what follows it; `None` while the input
--| holds less than a whole frame, or its length field is under 4.
def Frame.decode: (input: List Nat) → Option (Frame, List Nat)
  | [tag, a, b, c, d, ..more] => Frame.split tag (bigEndianValue [a, b, c, d]) more
  | _ => None

-- What the client sends

type Frontend =
  | Startup (user: Text) (database: Text)
  | Query (sql: Text)
  | Parse (sql: Text)
  | Bind (parameters: List (Option (List Nat)))
  | Execute
  | Sync
  | Terminate

def parameterBytes: Option (List Nat) → List Nat
  | None => [255, 255, 255, 255]
  | Some value => bigEndian 4 value.length ++ value

--| A message as the bytes to send. `Parse`, `Bind` and `Execute` use the
--| unnamed statement and portal, leave every parameter's type to the server,
--| and ask for every value as text.
def Frontend.encode: Frontend → List Nat
  | Startup user database =>
    let body := [0, 3, 0, 0] ++ cstring "user" ++ cstring user ++ cstring "database" ++ cstring database ++ [0]
    bigEndian 4 (body.length + 4) ++ body
  | Query sql => Frame.encode { tag = 81, body = cstring sql }
  | Parse sql => Frame.encode { tag = 80, body = [0] ++ cstring sql ++ [0, 0] }
  | Bind parameters => Frame.encode {
    tag = 66,
    body = [0, 0, 0, 0] ++ bigEndian 2 parameters.length ++ parameters.flatMap parameterBytes ++ [0, 0]
  }
  | Execute => Frame.encode { tag = 69, body = [0, 0, 0, 0, 0] }
  | Sync => Frame.encode { tag = 83, body = [] }
  | Terminate => Frame.encode { tag = 88, body = [] }

-- What the server sends

type Status = | Idle | InTransaction | FailedTransaction

type Backend =
  | AuthenticationOk
  | ParseComplete
  | BindComplete
  | DataRow (values: List (Option (List Nat)))
  | CommandComplete (tag: List Nat)
  | ErrorResponse (fields: List (Nat, List Nat))
  | ReadyForQuery (status: Status)
  | Other (frame: Frame)

--| The bytes up to the first zero, and what follows that zero.
def untilZero: (bytes: List Nat) → Option (List Nat, List Nat)
  | [] => None
  | [byte, ..rest] =>
    if byte == 0 then Some ([], rest)
    else
      let (text, after) <- untilZero rest
      Some ([byte, ..text], after)

--| `count` column values: a length and that many bytes each, or the length
--| 2^32 - 1 (-1 as the protocol reads it) for a null.
def columns: (count: Nat) → (bytes: List Nat) → Option (List (Option (List Nat)))
  | Zero, [] => Some []
  | Zero, _ => None
  | Succ fewer, [a, b, c, d, ..more] =>
    let length := bigEndianValue [a, b, c, d]
    if length == 4294967295 then
      let rest <- columns fewer more
      Some [None, ..rest]
    else if more.length < length then None
    else
      let rest <- columns fewer (more.drop length)
      Some [Some (more.take length), ..rest]
  | Succ _, _ => None

--| An error's fields, each a code byte and a text, ended by a zero.
def errorFields: (fuel: Nat) → (bytes: List Nat) → Option (List (Nat, List Nat))
  | _, [0] => Some []
  | Succ fuel, [code, ..rest] =>
    let (text, after) <- untilZero rest
    let more <- errorFields fuel after
    Some [(code, text), ..more]
  | _, _ => None

def Backend.decode (frame: Frame): Option Backend := match (frame.tag, frame.body) with
  | (82, [0, 0, 0, 0]) => Some AuthenticationOk
  | (49, []) => Some ParseComplete
  | (50, []) => Some BindComplete
  | (68, [high, low, ..values]) => (columns (bigEndianValue [high, low]) values).map DataRow
  | (67, body) =>
    let (tag, after) <- untilZero body
    if after.isEmpty then Some (CommandComplete tag) else None
  | (69, body) => (errorFields body.length body).map ErrorResponse
  | (90, [73]) => Some (ReadyForQuery Idle)
  | (90, [84]) => Some (ReadyForQuery InTransaction)
  | (90, [69]) => Some (ReadyForQuery FailedTransaction)
  | _ => Some (Other frame)

--| Every whole message in the input, and the bytes left over for the next
--| read; `None` for a message that breaks its own layout.
def Backend.decodeAll (fuel: Nat) (input: List Nat): Option (List Backend, List Nat) := match fuel with
  | Zero => Some ([], input)
  | Succ fewer =>
    match Frame.decode input with
      | None => Some ([], input)
      | Some (frame, rest) =>
        let message <- Backend.decode frame
        let (messages, left) <- Backend.decodeAll fewer rest
        Some ([message, ..messages], left)

-- Decode after encode

theorem bigEndianValueAppend ∀ (bytes: List Nat) (byte: Nat):
    bigEndianValue (bytes ++ [byte]) = bigEndianValue bytes * 256 + byte :=
  List.foldLeftAppend bytes 0 [byte] (sofar byte => sofar * 256 + byte)

--| A number that fits in `width` bytes is read back from them.
theorem bigEndianRoundTrip ∀ (width n: Nat) (fits: n < Nat.pow 256 width): bigEndianValue (bigEndian width n) = n :=
  match width with
    | Zero => arithmetic
    | Succ fewer =>
      calc bigEndianValue (bigEndian fewer (n / 256) ++ [n % 256])
        _ = bigEndianValue (bigEndian fewer (n / 256)) * 256 + n % 256 :=
          bigEndianValueAppend (bigEndian fewer (n / 256)) (n % 256)
        _ = n / 256 * 256 + n % 256 :=
          rewrite bigEndianRoundTrip fewer (n / 256) (Nat.divLtOfLtMul n 256 (Nat.pow 256 fewer) arithmetic)
        _ = n := (Nat.divModEq n 256).flipped

theorem Frame.splitWhole ∀ (tag: Nat) (body rest: List Nat):
    Frame.split tag (body.length + 4) (body ++ rest) = Some ({ tag, body }, rest) :=
  match cut: (body ++ rest).length < body.length + 4 - 4 with
    | True => arithmetic [List.lengthAppend body rest]
    | False => rewrite List.takeAppend body rest, List.dropAppend body rest

--| A frame is read back from its bytes, whatever follows them, when its
--| length fits the four bytes the protocol gives it.
theorem Frame.decodeEncode ∀ (frame: Frame) (rest: List Nat)
    (fits: frame.body.length + 4 < Nat.pow 256 4):
    Frame.decode (frame.encode ++ rest) = Some (frame, rest) :=
  match frame with
    | { tag, body } =>
      Eq.trans
        (Eq.cong (length => Frame.split tag length (body ++ rest)) (bigEndianRoundTrip 4 (body.length + 4) fits))
        (Frame.splitWhole tag body rest)

-- Tests: bytes assembled from the documentation's layouts

test "Query: 'Q', length 13, the text, a zero" :=
  (Query "SELECT 1").encode == [81, 0, 0, 0, 13, 83, 69, 76, 69, 67, 84, 32, 49, 0]

test "Sync and Terminate are a type byte and the length 4" :=
  Sync.encode == [83, 0, 0, 0, 4] ∧ Terminate.encode == [88, 0, 0, 0, 4]

test "StartupMessage has no type byte: length, version 3.0 as 196608, pairs, a zero" :=
  (Startup "ada" "db").encode
    == [0, 0, 0, 30, 0, 3, 0, 0, 117, 115, 101, 114, 0, 97, 100, 97, 0, 100, 97, 116, 97, 98, 97, 115, 101, 0, 100, 98,
      0, 0]

test "Parse: unnamed statement, the text, no parameter types" :=
  (Parse "SELECT $1").encode == [80, 0, 0, 0, 17, 0, 83, 69, 76, 69, 67, 84, 32, 36, 49, 0, 0, 0]

test "Bind: a parameter's text never joins the statement; a null is length -1" :=
  (Bind [Some (utf8 "'; drop table parcels; --"), None]).encode
    == [66, 0, 0, 0, 45, 0, 0, 0, 0, 0, 2, 0, 0, 0, 25]
      ++ utf8 "'; drop table parcels; --"
      ++ [255, 255, 255, 255, 0, 0]

--| What a server answers to the simple query `SELECT 1, NULL`, without the
--| row description: a row, the command's tag, and ready.
def answer: List Nat :=
  [68, 0, 0, 0, 15, 0, 2, 0, 0, 0, 1, 49, 255, 255, 255, 255]
    ++ [67, 0, 0, 0, 13, 83, 69, 76, 69, 67, 84, 32, 49, 0]
    ++ [90, 0, 0, 0, 5, 73]

test "a row, its tag and ReadyForQuery are read back" :=
  Backend.decodeAll 10 answer
    == Some ([DataRow [Some [49], None], CommandComplete (utf8 "SELECT 1"), ReadyForQuery Idle], [])

test "a message cut short by the network waits for the rest" :=
  Backend.decodeAll 10 (answer.take 33)
    == Some ([DataRow [Some [49], None], CommandComplete (utf8 "SELECT 1")], [90, 0, 0])

test "ErrorResponse: severity, SQLSTATE and message, by their code bytes" :=
  Backend.decodeAll 10
    ([69, 0, 0, 0, 24, 83] ++ cstring "ERROR" ++ [67] ++ cstring "23505" ++ [77] ++ cstring "dup" ++ [0])
    == Some ([ErrorResponse [(83, utf8 "ERROR"), (67, utf8 "23505"), (77, utf8 "dup")]], [])

test "AuthenticationOk, then ready inside a failed transaction" :=
  Backend.decodeAll 10 [82, 0, 0, 0, 8, 0, 0, 0, 0, 90, 0, 0, 0, 5, 69]
    == Some ([AuthenticationOk, ReadyForQuery FailedTransaction], [])

def main(): {IO} () := IO.print "ok"
