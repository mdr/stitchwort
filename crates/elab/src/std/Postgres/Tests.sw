import Postgres.Backend (
  ParseComplete,
  BindComplete,
  NoData,
  RowDescription,
  DataRow,
  CommandComplete,
  EmptyQuery,
  ErrorResponse,
  ReadyForQuery,
  Authentication
)
import Postgres.Auth (Accepted, Cleartext, Sasl, SaslContinue)
import Postgres.Frontend (Password, SaslInitial, SaslResponse, Terminate, Startup)
import Postgres.Status (Idle, FailedTransaction)
import Postgres.Outcome (Answered, Failed, OutOfStep)
import Postgres.Reading (More, Message, Refused)
import Postgres.Broken (UnknownType, BadLength, Malformed)
import Postgres.SignIn.Step (Listen, Reply, SignedIn, NoPassword, UnknownMethod, Astray)

-- Tests of `Postgres` (Postgres/Wire.sw, Postgres/Exchange.sw). The bytes
-- named `Postgres.Tests.Real` were captured from PostgreSQL 18.7 on 24
-- December 2026 (docs/reviews/SW-7860-postgres-session-probe.md, "Against a
-- real server"): what a client wrote, in hexadecimal, and all the server
-- answered to it. The client's own writes are checked against them byte
-- for byte, and the server's are read back cut into pieces of several
-- sizes.

--| The bytes that `hex` writes, two digits a byte.
def Postgres.Tests.fromHex (hex: Text): Bytes :=
  Bytes.fromNats ((hex.chunksOf 2).map (pair => (pair.utf8.toNatHex (maxDigits := 2)).getOr 0))

--| The start-up message for user and database `desk`, and the answer of a server that trusts: fifteen settings, the key, ready.

def Postgres.Tests.Real.startSent: Bytes :=
  Postgres.Tests.fromHex
      "000000510003000075736572006465736b006461746162617365006465736b00636c69656e745f656e636f64696e67005554463800446174655374796c650049534f0054696d655a6f6e65005554430000"

def Postgres.Tests.Real.startAnswered: Bytes :=
  Postgres.Tests.fromHex
      "5200000008000000005300000017696e5f686f745f7374616e646279006f6666005300000019696e74656765725f6461746574696d6573006f6e00530000001154696d655a6f6e650055544300530000001b496e74657276616c5374796c6500706f7374677265730053000000207365617263685f7061746800222475736572222c207075626c696300530000001569735f737570657275736572006f66660053000000166170706c69636174696f6e5f6e616d650000530000002664656661756c745f7472616e73616374696f6e5f726561645f6f6e6c79006f666600530000001a736372616d5f697465726174696f6e730034303936005300000017446174655374796c650049534f2c204d44590053000000237374616e646172645f636f6e666f726d696e675f737472696e6773006f6e00530000001f73657373696f6e5f617574686f72697a6174696f6e006465736b005300000019636c69656e745f656e636f64696e6700555446380053000000187365727665725f76657273696f6e0031382e370053000000197365727665725f656e636f64696e670055544638004b0000000c000046b51e07db055a0000000549"

--| An insert of `saw`, 2 and 0 that returns its key.
def Postgres.Tests.Real.insertSent: Bytes :=
  Postgres.Tests.fromHex
      "500000005600696e7365727420696e746f2022746f6f6c73222028226e616d65222c20226f776e6564222c20226c656e7422292076616c756573202824312c2024322c202433292072657475726e696e67206964000000420000001d0000000000030000000373617700000001320000000130000044000000065000450000000900000000005300000004"

def Postgres.Tests.Real.insertAnswered: Bytes :=
  Postgres.Tests.fromHex
      "31000000043200000004540000001b00016964000000402b0001000000140008ffffffff0000440000000b00010000000131430000000f494e5345525420302031005a0000000549"

--| `BEGIN`, a savepoint, the same insert again and the savepoint's release in one write: the name is taken.
def Postgres.Tests.Real.clashSent: Bytes :=
  Postgres.Tests.fromHex
      "500000000d00424547494e000000420000000c0000000000000000440000000650004500000009000000000050000000170053415645504f494e5420636c617368000000420000000c00000000000000004400000006500045000000090000000000500000005600696e7365727420696e746f2022746f6f6c73222028226e616d65222c20226f776e6564222c20226c656e7422292076616c756573202824312c2024322c202433292072657475726e696e67206964000000420000001d000000000003000000037361770000000131000000013000004400000006500045000000090000000000500000001f0052454c454153452053415645504f494e5420636c617368000000420000000c000000000000000044000000065000450000000900000000005300000004"

def Postgres.Tests.Real.clashAnswered: Bytes :=
  Postgres.Tests.fromHex
      "310000000432000000046e00000004430000000a424547494e00310000000432000000046e00000004430000000e53415645504f494e540031000000043200000004540000001b00016964000000402b0001000000140008ffffffff000045000000c0534552524f5200564552524f5200433233353035004d6475706c6963617465206b65792076616c75652076696f6c6174657320756e6971756520636f6e73747261696e742022746f6f6c735f6e616d655f6b65792200444b657920286e616d65293d287361772920616c7265616479206578697374732e00737075626c69630074746f6f6c73006e746f6f6c735f6e616d655f6b657900466e6274696e736572742e63004c36373300525f62745f636865636b5f756e6971756500005a0000000545"

--| Back to the savepoint, and its release.
def Postgres.Tests.Real.undoSent: Bytes :=
  Postgres.Tests.fromHex
      "500000002300524f4c4c4241434b20544f2053415645504f494e5420636c617368000000420000000c00000000000000004400000006500045000000090000000000500000001f0052454c454153452053415645504f494e5420636c617368000000420000000c000000000000000044000000065000450000000900000000005300000004"

def Postgres.Tests.Real.undoAnswered: Bytes :=
  Postgres.Tests.fromHex
      "310000000432000000046e00000004430000000d524f4c4c4241434b00310000000432000000046e00000004430000000c52454c45415345005a0000000554"

--| A savepoint, an insert of `axe` and the release.
def Postgres.Tests.Real.againSent: Bytes :=
  Postgres.Tests.fromHex
      "50000000170053415645504f494e5420636c617368000000420000000c00000000000000004400000006500045000000090000000000500000005600696e7365727420696e746f2022746f6f6c73222028226e616d65222c20226f776e6564222c20226c656e7422292076616c756573202824312c2024322c202433292072657475726e696e67206964000000420000001d000000000003000000036178650000000131000000013000004400000006500045000000090000000000500000001f0052454c454153452053415645504f494e5420636c617368000000420000000c000000000000000044000000065000450000000900000000005300000004"

def Postgres.Tests.Real.againAnswered: Bytes :=
  Postgres.Tests.fromHex
      "310000000432000000046e00000004430000000e53415645504f494e540031000000043200000004540000001b00016964000000402b0001000000140008ffffffff0000440000000b00010000000133430000000f494e534552542030203100310000000432000000046e00000004430000000c52454c45415345005a0000000554"

--| `COMMIT`.
def Postgres.Tests.Real.commitSent: Bytes :=
  Postgres.Tests.fromHex
      "500000000e00434f4d4d4954000000420000000c000000000000000044000000065000450000000900000000005300000004"

def Postgres.Tests.Real.commitAnswered: Bytes :=
  Postgres.Tests.fromHex "310000000432000000046e00000004430000000b434f4d4d4954005a0000000549"

--| `select $1::bigint / 0` with the value 1, outside a transaction.
def Postgres.Tests.Real.divideSent: Bytes :=
  Postgres.Tests.fromHex
      "500000001d0073656c6563742024313a3a626967696e74202f203000000042000000110000000000010000000131000044000000065000450000000900000000005300000004"

def Postgres.Tests.Real.divideAnswered: Bytes :=
  Postgres.Tests.fromHex
      "31000000044500000043534552524f5200564552524f5200433232303132004d6469766973696f6e206279207a65726f0046696e74382e63004c3937320052696e74383464697600005a0000000549"

--| Both rows of the table.
def Postgres.Tests.Real.selectSent: Bytes :=
  Postgres.Tests.fromHex
      "50000000290073656c656374202a2066726f6d2022746f6f6c7322206f72646572206279206964000000420000000c000000000000000044000000065000450000000900000000005300000004"

def Postgres.Tests.Real.selectAnswered: Bytes :=
  Postgres.Tests.fromHex
      "31000000043200000004540000006100046964000000402b0001000000140008ffffffff00006e616d65000000402b000200000019ffffffffffff00006f776e6564000000402b0003000000140008ffffffff00006c656e74000000402b0004000000140008ffffffff0000440000001c000400000001310000000373617700000001320000000130440000001c000400000001330000000361786500000001310000000130430000000d53454c4543542032005a0000000549"

--| Terminate, which the server doesn't answer.
def Postgres.Tests.Real.terminateSent: Bytes := Postgres.Tests.fromHex "5800000004"

--| `bytes` in pieces of `size`, the last perhaps shorter.
def Postgres.Tests.inPieces (size: Nat) (bytes: Bytes): (fuel: Nat) → List Bytes
  | Zero => []
  | Succ fuel => if bytes.isEmpty then [] else [bytes.take size, ..Postgres.Tests.inPieces size (bytes.drop size) fuel]

--| Every message a reader gives when fed `pieces` one at a time and asked
--| after each, and the reader at the end.
def Postgres.Tests.fed (reader: Postgres.Reader): (pieces: List Bytes) → (List Postgres.Backend, Postgres.Reader)
  | [] => ([], reader)
  | [piece, ..later] =>
    let (messages, after) := (reader.feed piece).takeAll
    let (more, last) := Postgres.Tests.fed after later
    (messages ++ more, last)

--| The server's messages in `bytes`, arriving in pieces of `size`.
def Postgres.Tests.messages (size: Nat) (bytes: Bytes): List Postgres.Backend :=
  (Postgres.Tests.fed Postgres.Reader.start (Postgres.Tests.inPieces size bytes bytes.length)).fst

--| An outcome in a line, with everything a caller is given.
def Postgres.Tests.told: Option Postgres.Outcome → Text
  | None => "unfinished"
  | Some (Answered answers status) =>
    let each := answers.map (answer =>
      let columns := answer.columns.map (column => "${column.name}:${column.typeNumber}")
      "${answer.tag} ${columns} ${answer.rows} ${answer.changed}")
    "${Text.joinWith each "; "} (${status.describe})"
  | Some (Failed error status) => "${error.describe} (${status.describe})"
  | Some (OutOfStep why) => "out of step: ${why}"

--| What the answer to a write of `statements` statements comes to, read
--| in pieces of each of several sizes: the one line they all give, or the
--| lines if they differ.
def Postgres.Tests.outcome (statements: Nat) (answered: Bytes): Text :=
  let lines := [1, 2, 3, 7, 64, 100000].map (size =>
    Postgres.Tests.told (Postgres.Exchange.run statements (Postgres.Tests.messages size answered)))
  match lines.unique with
    | [line] => line
    | differing => "the cuts differ: ${differing}"

def Postgres.Tests.insertTool: Text :=
  "insert into \"tools\" (\"name\", \"owned\", \"lent\") values ($1, $2, $3) returning id"

test "Postgres: the writes are the bytes a real server was sent" :=
  (Postgres.Frontend.startup "desk" "desk").toBytes == Some Postgres.Tests.Real.startSent
    ∧ Postgres.Exchange.write [(Postgres.Tests.insertTool, [Some "saw", Some "2", Some "0"])]
      == Some Postgres.Tests.Real.insertSent
    ∧ Postgres.Exchange.write [
      ("BEGIN", []),
      ("SAVEPOINT clash", []),
      (Postgres.Tests.insertTool, [Some "saw", Some "1", Some "0"]),
      ("RELEASE SAVEPOINT clash", [])
    ]
      == Some Postgres.Tests.Real.clashSent
    ∧ Postgres.Exchange.write [("ROLLBACK TO SAVEPOINT clash", []), ("RELEASE SAVEPOINT clash", [])]
      == Some Postgres.Tests.Real.undoSent
    ∧ Postgres.Exchange.write [("COMMIT", [])] == Some Postgres.Tests.Real.commitSent
    ∧ Postgres.Exchange.write [("select $1::bigint / 0", [Some "1"])] == Some Postgres.Tests.Real.divideSent
    ∧ Postgres.Exchange.write [("select * from \"tools\" order by id", [])] == Some Postgres.Tests.Real.selectSent
    ∧ Terminate.toBytes == Some Postgres.Tests.Real.terminateSent

test "Postgres: a null is a length of -1, and an empty text a length of 0" :=
  (Postgres.Frontend.Bind [None, Some Bytes.empty, Some "é".utf8]).toBytes
    == Some
      (Bytes.fromNats [66, 0, 0, 0, 26, 0, 0, 0, 0, 0, 3, 255, 255, 255, 255, 0, 0, 0, 0, 0, 0, 0, 2, 195, 169, 0, 0])

test "Postgres: a real server's answers, cut into pieces of any size, come to the same" :=
  [
    Postgres.Tests.outcome 1 Postgres.Tests.Real.insertAnswered,
    Postgres.Tests.outcome 4 Postgres.Tests.Real.clashAnswered,
    Postgres.Tests.outcome 2 Postgres.Tests.Real.undoAnswered,
    Postgres.Tests.outcome 3 Postgres.Tests.Real.againAnswered,
    Postgres.Tests.outcome 1 Postgres.Tests.Real.commitAnswered,
    Postgres.Tests.outcome 1 Postgres.Tests.Real.divideAnswered,
    Postgres.Tests.outcome 1 Postgres.Tests.Real.selectAnswered
  ]
    == ["INSERT 0 1 [\"id:20\"] [[Some \"1\"]] Some 1 (idle)", "error 23505 (tools_name_key) (in a failed transaction)",
      "ROLLBACK [] [] None; RELEASE [] [] None (in a transaction)",
      "SAVEPOINT [] [] None; INSERT 0 1 [\"id:20\"] [[Some \"3\"]] Some 1; RELEASE [] [] None (in a transaction)",
      "COMMIT [] [] None (idle)", "error 22012 (idle)",
      "SELECT 2 [\"id:20\", \"name:25\", \"owned:20\", \"lent:20\"] [[Some \"1\", Some \"saw\", Some \"2\", Some \"0\"], [Some \"3\", Some \"axe\", Some \"1\", Some \"0\"]] None (idle)"]

test "Postgres: a real error's fields, and nothing of the row in what prints" :=
  match Postgres.Exchange.run 4 (Postgres.Tests.messages 5 Postgres.Tests.Real.clashAnswered) with
    | Some (Failed error FailedTransaction) =>
      (error.severity, error.code, error.schema, error.table, error.column, error.constraint)
        == ("ERROR", "23505", Some "public", Some "tools", None, Some "tools_name_key")
        ∧ error.message.reveal == "duplicate key value violates unique constraint \"tools_name_key\""
        ∧ error.detail.map (.reveal) == Some "Key (name)=(saw) already exists."
        ∧ error.hint.isNone
        ∧ !("${error}".contains "saw")
        ∧ !("${error}".contains "duplicate")
        ∧ error.describe == "error 23505 (tools_name_key)"
    | _ => False

test "Postgres: signing in to a real server that trusts" :=
  let steps :=
    (Postgres.Tests.messages 3 Postgres.Tests.Real.startAnswered).foldLeft
      (Listen, Postgres.SignIn.start None)
      ((_, signIn) message => signIn.hear message)
  match steps.fst with
    | SignedIn session =>
      session.status == Idle
        ∧ session.settings.length == 15
        ∧ session.settings.lookup "server_version" == Some "18.7"
        ∧ session.settings.lookup "client_encoding" == Some "UTF8"
        ∧ session.process == 18101
        ∧ session.key.length == 4
    | _ => False

test "Postgres: a cleartext password is sent once, when asked for, and never printed" :=
  let asked := (Postgres.SignIn.start (Some (Secret.of "hunter2"))).hear (Authentication Cleartext)
  let written := match asked.fst with
    | Reply message => message.toBytes
    | _ => None
  let again := asked.snd.hear (Authentication Cleartext)
  let done := (asked.snd.hear (Authentication Accepted)).snd.hear (ReadyForQuery Idle)
  written == Some (Bytes.fromNats [112, 0, 0, 0, 12, 104, 117, 110, 116, 101, 114, 50, 0])
    ∧ !("${asked.fst}".contains "hunter2")
    ∧ !("${asked.snd}".contains "hunter2")
    ∧ (again.fst |> matches | Astray _)
    ∧ (done.fst |> matches | SignedIn _)

test "Postgres: sign-in this client can't do, or isn't given the means to, is a value" :=
  let fresh := Postgres.SignIn.start None
  let noNonce := Postgres.SignIn.start (Some (Secret.of "hunter2"))
  let sasl := (Bytes.fromNats [82, 0, 0, 0, 23, 0, 0, 0, 10]).append "SCRAM-SHA-256\u{0}\u{0}".utf8
  ((fresh.hear (Authentication Cleartext)).fst |> matches | NoPassword)
    ∧ (match (Postgres.read sasl).fst with
      | Message (Authentication (Sasl ["SCRAM-SHA-256"])) => True
      | _ => False)
    ∧ ((fresh.hear (Authentication (Sasl ["SCRAM-SHA-256"]))).fst |> matches | NoPassword)
    ∧ (match (noNonce.hear (Authentication (Sasl ["SCRAM-SHA-256"]))).fst with
      | UnknownMethod method => method == "SASL (SCRAM-SHA-256)"
      | _ => False)
    ∧ ((fresh.hear (ReadyForQuery Idle)).fst |> matches | Astray _)
    ∧ ((fresh.hear (DataRow [])).fst |> matches | Astray _)

test "Postgres: SCRAM's messages are written and read" :=
  (SaslInitial "SCRAM-SHA-256" "n,,n=,r=abc".utf8).toBytes
    == Some
      ((Bytes.fromNats [112, 0, 0, 0, 33]).append "SCRAM-SHA-256\u{0}".utf8
        |> .append (Bytes.fromNats [0, 0, 0, 11])
        |> .append "n,,n=,r=abc".utf8)
    ∧ (SaslResponse "c=biws".utf8).toBytes == Some ((Bytes.fromNats [112, 0, 0, 0, 10]).append "c=biws".utf8)
    ∧ (match (Postgres.read ((Bytes.fromNats [82, 0, 0, 0, 11, 0, 0, 0, 11]).append "r=x".utf8)).fst with
      | Message (Authentication (SaslContinue data)) => data == "r=x".utf8
      | _ => False)

test "Postgres: a name or a statement with a zero byte isn't sent" :=
  (Postgres.Frontend.startup "desk\u{0}database\u{0}postgres" "desk").toBytes == None
    ∧ (Postgres.Frontend.startup "desk" "de\u{0}sk").toBytes == None
    ∧ (Startup [("user", "desk"), ("a\u{0}b", "c")]).toBytes == None
    ∧ (Startup [("user", "desk"), ("", "c")]).toBytes == None
    ∧ (Password (Secret.of "a\u{0}b")).toBytes == None
    ∧ Postgres.Exchange.write [("select 1\u{0}", [])] == None
    ∧ Postgres.Exchange.write [("select $1", [Some "a\u{0}b"])] != None

test "Postgres: a statement with more values than their two-byte count can say isn't sent" :=
  (Postgres.Frontend.Bind (List.replicate 65536 None)).toBytes == None

test "Postgres: nonsense is refused at once, and half a message waited for" :=
  let read := (bytes: Bytes) => (Postgres.read bytes).fst
  (read "HTTP/1.1 400 Bad Request\r\n".utf8 |> matches | Refused (UnknownType 72))
    ∧ (read (Bytes.fromNats [90]) |> matches | More)
    ∧ (read (Bytes.fromNats [90, 0, 0, 0]) |> matches | More)
    ∧ (read (Bytes.fromNats [90, 0, 0, 0, 3]) |> matches | Refused (BadLength 90 3))
    ∧ (read (Bytes.fromNats [90, 0, 16, 0, 1]) |> matches | Refused (BadLength 90 1048577))
    ∧ (read (Bytes.fromNats [68, 0, 16, 0, 1]) |> matches | More)
    ∧ (read (Bytes.fromNats [68, 4, 0, 0, 1]) |> matches | Refused (BadLength 68 67108865))
    ∧ (read (Bytes.fromNats [90, 0, 0, 0, 5]) |> matches | More)
    ∧ (read (Bytes.fromNats [90, 0, 0, 0, 5, 88]) |> matches | Refused (Malformed 90))
    ∧ (read (Bytes.fromNats [90, 0, 0, 0, 6, 73, 73]) |> matches | Refused (Malformed 90))
    ∧ (read (Bytes.fromNats [68, 0, 0, 0, 10, 0, 1, 0, 0, 0, 9]) |> matches | Refused (Malformed 68))
    ∧ (read (Bytes.fromNats [67, 0, 0, 0, 6, 255, 0]) |> matches | Refused (Malformed 67))
    ∧ (read (Bytes.fromNats [84, 0, 0, 0, 6, 255, 255]) |> matches | Refused (Malformed 84))

test "Postgres: a reader that has refused stays refused, and keeps nothing" :=
  let reader := Postgres.Reader.start.feed (Bytes.fromNats [90, 0, 0, 0, 5, 73, 71]) |> .feed (Bytes.fromNats [1, 2])
  let (messages, after) := reader.takeAll
  let later := after.feed (Bytes.fromNats [90, 0, 0, 0, 5, 73])
  (messages |> matches | [ReadyForQuery Idle])
    ∧ after.refused == Some (UnknownType 71)
    ∧ (later.next.fst |> matches | Refused (UnknownType 71))
    ∧ later.size == 0
    ∧ !after.isIdle
    ∧ Postgres.Reader.start.isIdle

test "Postgres: a real row with a null in it" :=
  -- From real-messages.txt: `select 1::bigint as one, null::text as nothing`.
  let row := Postgres.Wire.framed 68 (Bytes.fromNats [0, 2, 0, 0, 0, 1, 49, 255, 255, 255, 255])
  let columns := RowDescription [{ name = "one", typeNumber = 20 }, { name = "nothing", typeNumber = 25 }]
  match (Postgres.read row).fst with
    | Message data =>
      Postgres.Tests.told
        (Postgres.Exchange.run 1 [
          ParseComplete,
          BindComplete,
          columns,
          data,
          CommandComplete "SELECT 1",
          ReadyForQuery Idle
        ])
        == "SELECT 1 [\"one:20\", \"nothing:25\"] [[Some \"1\", None]] None (idle)"
    | _ => False

test "Postgres: an error after CommandComplete is the answer, as a constraint checked at the end gives" :=
  -- The order a real server sent (real-messages.txt): `INSERT 0 1`, then 23505, then ReadyForQuery.
  match Postgres.Error.ofFields [(83, "ERROR"), (67, "23505"), (77, "duplicate key"), (110, "later_n_key")] with
    | Some error =>
      Postgres.Tests.told
        (Postgres.Exchange.run 1 [
          ParseComplete,
          BindComplete,
          NoData,
          CommandComplete "INSERT 0 1",
          ErrorResponse error,
          ReadyForQuery Idle
        ])
        == "error 23505 (later_n_key) (idle)"
    | None => False

test "Postgres: an empty statement is answered, with no rows" :=
  Postgres.Tests.told (Postgres.Exchange.run 1 [ParseComplete, BindComplete, NoData, EmptyQuery, ReadyForQuery Idle])
    == " [] [] None (idle)"

test "Postgres: a message out of its place ends the exchange as a value" :=
  let told := (messages: List Postgres.Backend) => Postgres.Tests.told (Postgres.Exchange.run 1 messages)
  [
    told [DataRow [Some "secret".utf8]],
    told [ParseComplete, ReadyForQuery Idle],
    told [ParseComplete, BindComplete, NoData, CommandComplete "SELECT 0", ParseComplete],
    told [ParseComplete, BindComplete, RowDescription [], DataRow [Some "secret".utf8]],
    told [
      ParseComplete,
      BindComplete,
      RowDescription [{ name = "a", typeNumber = 25 }],
      DataRow [Some (Bytes.fromNats [255])]
    ],
    told [Authentication Accepted],
    told [ParseComplete, BindComplete],
    Postgres.Tests.told
      (((Postgres.Exchange.start 1 (maxBytes := 20)).hearAll [
        ParseComplete,
        BindComplete,
        RowDescription [],
        DataRow [],
        DataRow []
      ]).outcome)
  ]
    == ["out of step: DataRow came while waiting for ParseComplete",
      "out of step: ReadyForQuery came while waiting for BindComplete",
      "out of step: ParseComplete came while waiting for ReadyForQuery",
      "out of step: a row came with the wrong number of values",
      "out of step: a row came with a value that isn't UTF-8",
      "out of step: Authentication came while waiting for ParseComplete", "unfinished",
      "out of step: more rows came than the exchange accepts"]

test "Postgres: rows changed, from the tag" :=
  let changed := (tag: Text) => ({ columns = [], rows = [], tag }: Postgres.Answer).changed
  ["INSERT 0 3", "UPDATE 12", "DELETE 0", "MERGE 2", "SELECT 5", "COMMIT", "", "UPDATE", "UPDATE many"].map changed
    == [Some 3, Some 12, Some 0, Some 2, None, None, None, None, None]

test "Postgres: numbers both ways" :=
  Postgres.Wire.int32 196608 == Bytes.fromNats [0, 3, 0, 0]
    ∧ Postgres.Wire.int16 65535 == Bytes.fromNats [255, 255]
    ∧ Postgres.Wire.toNumber (Bytes.fromNats [255, 255, 255, 255]) == 4294967295
    ∧ Postgres.Wire.toNumber (Postgres.Wire.int32 305419896) == 305419896
    ∧ Postgres.Wire.toNumber Bytes.empty == 0
