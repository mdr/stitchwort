import Http.Wire.Framing (Length, Chunked)
import Http.Wire.Chunks (Wait, Whole, Bad)
import Http.ResponseReader.Ending (NoBody, Counted, InChunks, AtClose)
import Http.ResponseReader.Took (Another, Headed)
import Http.ResponseReader.Looked (Waiting, Stopped, Ended)
import Http.ResponseReader.Stage (AtHead, ToLength, ToLastChunk, ToClose, Finished)

--| Reading a response from the bytes a connection gives: the client's
--| side of Http/Wire.sw. No network is in it.
--|
--|   import Std (Http)
--|   import Std.Http.Method (Get)
--|
--|   test "a response" :=
--|     (Http.readResponse Get "HTTP/1.1 200 OK\r\ncontent-length: 2\r\n\r\nhi".utf8).map (.body.toTextLossy) == Ok "hi"
--|
--| The bytes are a stranger's, and the reader is strict: where two
--| programs could disagree about where a response ends, it refuses the
--| response. A refusal is a sentence for a log, which quotes nothing that
--| was sent.
--|
--| **Where the body ends** (RFC 9112 §6.3):
--|
--| - The answer to a `HEAD`, a 204 and a 304 have no body, whatever their
--|   headers say.
--| - `content-length` says how many bytes, or `transfer-encoding: chunked`
--|   that the body comes in chunks. Both at once, two lengths that differ
--|   and any other encoding are refused.
--| - With neither, the body is what comes until the other side closes the
--|   connection. A body cut short by a program that died looks the same as
--|   a whole one then, and nothing here can tell.
--|
--| **Refused besides**: a version other than HTTP/1.1 and HTTP/1.0; a
--| status line without its three digits and the space after them, or with a
--| status outside 100 to 599; a line that ends without a carriage return; a
--| header folded onto a second line, with a blank before its colon, with a
--| control byte or with bytes that aren't UTF-8; chunk extensions and
--| trailers; a head or a body over its limit; and a body that was packed
--| (`content-encoding: gzip`), since nothing here unpacks one.
--|
--| **Interim responses**, those from 100 to 199, are skipped, at most four
--| of them, and are never the answer. A 101 is refused: it says that what
--| follows isn't HTTP.
--|
--| Bytes after the response are never looked at.
-- docs/proposals/http-client.md §7.3.

--| How a response's body ends.
type Http.ResponseReader.Ending =
  | NoBody -- there is no body
  | Counted (bytes: Nat)
  | InChunks
  | AtClose -- when the other side closes the connection

--| The lines of a head read so far: the status line's code and whether it
--| said HTTP/1.0 (`None` before it), the headers, newest first, and how many;
--| how many more bytes the head may have, interim responses included; and
--| how many of those there were.
type Http.ResponseReader.Head = {
  status: Option (Nat, Bool) := None,
  headers: List Http.Header := [],
  count: Nat := 0,
  left: Nat,
  interim: Nat := 0
}

--| How many interim responses are skipped before one is too many.
def Http.ResponseReader.mostInterim: Nat := 4

--| The status line, without its line end: the code, from 100 to 599, and
--| whether the version is HTTP/1.0. The words after the code are for
--| people, and dropped.
def Http.ResponseReader.statusLine (line: Bytes): {Throw Http.Refusal} (Nat, Bool) :=
  let old := line.startsWith "HTTP/1.0 ".utf8
  Throw.ensure
    (old ∨ line.startsWith "HTTP/1.1 ".utf8)
    (Http.Wire.no 502 "the answer doesn't start with HTTP/1.1 or HTTP/1.0")
  let code :=
    ((line.slice 9 12).toNatDecimal (maxDigits := 3)).orThrow
      (Http.Wire.no 502 "the version is followed by a status of three digits")
  Throw.ensure
    ((line.slice 12 13) == " ".utf8 ∧ 100 ≤ code ∧ code ≤ 599)
    (Http.Wire.no 502 "the status is three digits, 100 to 599, and then a space")
  Throw.ensure
    ((line.drop 13).toList.all (byte => (32 ≤ byte.value ∧ byte.value ≠ 127) ∨ byte.value == 9))
    (Http.Wire.no 502 "the status line has a control byte")
  (code, old)

--| Whether a `content-encoding` header's value says that nothing was done
--| to the body.
def Http.ResponseReader.isPlain (value: Text): Bool := (value.split ',').all (.trim.toAsciiLower == "identity")

--| Where the body ends, from a final response's status and headers.
--| `silent` says that the request was a `HEAD`. The headers of a response
--| that has no body are held to the same rules, but not to the limit: they
--| speak of the body that a `GET` would have had.
def Http.ResponseReader.ending (limits: Http.Limits) (silent old: Bool) (status: Http.Status) (headers: Http.Headers):
    {Throw Http.Refusal} Http.ResponseReader.Ending :=
  let bodiless := silent ∨ status.bodiless
  let encodings := headers.getAll "transfer-encoding"
  Throw.ensure (¬old ∨ encodings.isEmpty) (Http.Wire.no 502 "an HTTP/1.0 answer has no Transfer-Encoding")
  let said :=
    if encodings.isEmpty ∧ (headers.getAll "content-length").isEmpty then AtClose
    else
      -- `toNatDecimal` takes 19 digits at most, so this is no limit.
      match Http.Wire.framing
        { limits | body = if bodiless then 9999999999999999999 else limits.body }
        False
        headers with
        | Length 0 => NoBody
        | Length bytes => Counted bytes
        | Chunked => InChunks
  match said with
    | _ if bodiless => NoBody
    | NoBody => NoBody
    | ending =>
      Throw.ensure
        ((headers.getAll "content-encoding").all Http.ResponseReader.isPlain)
        (Http.Wire.no 502 "the body is packed (Content-Encoding), and only a plain one is read")
      ending

--| What one more line makes of a head: a head that wants another line, or
--| the whole head of the final response, with no body yet, and where its
--| body ends.
type Http.ResponseReader.Took =
  | Another (head: Http.ResponseReader.Head)
  | Headed (response: Http.Response) (ending: Http.ResponseReader.Ending)

--| The head after one more line, without its line end.
def Http.ResponseReader.take (limits: Http.Limits) (silent: Bool) (head: Http.ResponseReader.Head) (line: Bytes):
    {Throw Http.Refusal} Http.ResponseReader.Took :=
  match head.status with
    | None => Another { head | status = Some (Http.ResponseReader.statusLine line) }
    | Some (code, old) =>
      if ¬line.isEmpty then
        Throw.ensure
          (head.count < limits.headerLines)
          (Http.Wire.no 502 "the answer has over ${limits.headerLines} header lines")
        Another { head | headers = [Http.Wire.header line, ..head.headers], count = head.count + 1 }
      else
        let headers: Http.Headers := { entries = head.headers.reverse }
        match Http.Status.parse code with
          | Some status =>
            Headed { status, headers, body = Bytes.empty } (Http.ResponseReader.ending limits silent old status headers)
          | None =>
            Throw.ensure (code ≠ 101) (Http.Wire.no 502 "it changed to another protocol (101), which nobody asked for")
            Throw.ensure
              ((headers.getAll "content-length").isEmpty ∧ (headers.getAll "transfer-encoding").isEmpty)
              (Http.Wire.no 502 "an interim answer says that it has a body")
            Throw.ensure
              (head.interim < Http.ResponseReader.mostInterim)
              (Http.Wire.no 502 "over ${Http.ResponseReader.mostInterim} interim answers")
            Another { left = head.left, interim = head.interim + 1 }

--| What the bytes so far hold of the head: not all of it (the lines read,
--| and the bytes of the line that hasn't ended), a refusal, or the head of
--| the final response and the bytes after it.
type Http.ResponseReader.Looked =
  | Waiting (head: Http.ResponseReader.Head) (unread: Bytes)
  | Stopped (why: Text)
  | Ended (response: Http.Response) (ending: Http.ResponseReader.Ending) (after: Bytes)

theorem Http.ResponseReader.lineFeedLength: "\n".utf8.length = 1 := byComputing

--| Reads the lines in `bytes`, the first `searched` of which are known to
--| hold no line end. Each line is judged as it ends, so a refusal depends on
--| the bytes up to it and on none after.
@[tailrec]
def Http.ResponseReader.lines (limits: Http.Limits) (silent: Bool) (head: Http.ResponseReader.Head)
    (searched: Nat) (bytes: Bytes):
    Http.ResponseReader.Looked
    decreasing bytes.length
:=
  match found: (bytes.take head.left).find searched "\n".utf8 with
    | None =>
      if head.left < bytes.length then Stopped "the answer's headers are over ${limits.headers} bytes"
      else Waiting head bytes
    | Some at =>
      if ¬(bytes.take at).endsWith "\r".utf8 then Stopped "a line of the answer ends with a bare line feed"
      else
        match Throw.toResult (() => Http.ResponseReader.take limits silent head (bytes.take (at - 1))) with
          | Err refusal => Stopped refusal.reason
          | Ok (Headed response ending) => Ended response ending (bytes.drop (at + 1))
          | Ok (Another next) =>
            Http.ResponseReader.lines limits silent
              { next | left = head.left - (at + 1) }
              0
              (bytes.drop (at + 1))
              [decreasing := arithmetic [
                Bytes.lengthDrop bytes (at + 1),
                Bytes.findFits (bytes.take head.left) searched "\n".utf8 at found,
                Bytes.lengthTakeLe bytes head.left,
                Http.ResponseReader.lineFeedLength
              ]]

--| Where a reader is: in the head (and how many of its unread bytes hold no
--| line end), in a body of known length, in chunks (the limit left, and
--| the chunks so far, newest first), in a body that ends when the
--| connection does, or finished, with the response or why there is none.
type Http.ResponseReader.Stage =
  | AtHead (head: Http.ResponseReader.Head) (searched: Nat)
  | ToLength (response: Http.Response) (count: Nat)
  | ToLastChunk (response: Http.Response) (left: Nat) (done: List Bytes)
  | ToClose (response: Http.Response)
  | Finished (read: Result Http.Response Text)

--| Where the reading of one response has got to. It performs nothing:
--| whoever has the connection feeds it what arrives
--| ([`Http.ResponseReader.feed`]) until it is finished
--| ([`Http.ResponseReader.finished`]), or the other side closes
--| ([`Http.ResponseReader.closed`]).
--|
--| It keeps its place, so the work is in proportion to the bytes, however
--| they are cut. Bytes not read yet are `unread` and then `pieces`, newest
--| first, `size` in all, and are looked at once there are `need` of them.
type Http.ResponseReader = {
  limits: Http.Limits,
  silent: Bool,
  stage: Http.ResponseReader.Stage,
  unread: Bytes := Bytes.empty,
  pieces: List Bytes := [],
  count: Nat := 0,
  size: Nat := 0,
  need: Nat := 0
}

--| A reader of the answer to a request made with `method`, which has been
--| fed nothing. Of the limits, `headers` is for the whole head, the status
--| line and any interim responses included, and `requestLine` means nothing
--| here.
def Http.ResponseReader.start (method: Http.Method) (limits: Http.Limits := Http.Limits.default): Http.ResponseReader :=
  { limits, silent = method.name == "HEAD", stage = AtHead { left = limits.headers } 0 }

--| The reader at `stage` with `bytes` unread, to be looked at once there are
--| `need`.
def Http.ResponseReader.holding (reader: Http.ResponseReader) (stage: Http.ResponseReader.Stage)
    (bytes: Bytes) (need: Nat):
    Http.ResponseReader :=
  { limits = reader.limits, silent = reader.silent, stage, unread = bytes, size = bytes.length, need }

--| The reader finished, with this answer.
def Http.ResponseReader.over (reader: Http.ResponseReader) (read: Result Http.Response Text): Http.ResponseReader :=
  reader.holding (Finished read) Bytes.empty 0

--| What the reader makes of `bytes`, all it holds, past the head.
def Http.ResponseReader.lookBody (reader: Http.ResponseReader) (stage: Http.ResponseReader.Stage) (bytes: Bytes):
    Http.ResponseReader :=
  match stage with
    | ToLength response count =>
      if bytes.length < count then reader.holding stage bytes count
      else reader.over (Ok { response | body = bytes.take count })
    | ToLastChunk response left done =>
      match Http.Wire.chunks left done bytes with
        | Wait less sofar unread need => reader.holding (ToLastChunk response less sofar) unread need
        | Whole body _ => reader.over (Ok { response | body })
        | Bad refusal => reader.over (Err refusal.reason)
    | ToClose _ =>
      let most := reader.limits.body
      if most < bytes.length then reader.over (Err "the body is over ${most} bytes")
      else reader.holding stage bytes (most + 1)
    | _ => reader

--| What the reader makes of `bytes`, all it holds.
def Http.ResponseReader.look (reader: Http.ResponseReader) (bytes: Bytes): Http.ResponseReader :=
  let AtHead head searched := reader.stage else reader.lookBody reader.stage bytes
  match Http.ResponseReader.lines reader.limits reader.silent head searched bytes with
    | Waiting reached unread => reader.holding (AtHead reached unread.length) unread 0
    | Stopped why => reader.over (Err why)
    | Ended response ending after =>
      match ending with
        | NoBody => reader.over (Ok response)
        | Counted count => reader.lookBody (ToLength response count) after
        | InChunks => reader.lookBody (ToLastChunk response reader.limits.body []) after
        | AtClose => reader.lookBody (ToClose response) after

--| The bytes the reader holds and hasn't read.
def Http.ResponseReader.joined (reader: Http.ResponseReader): Bytes := Http.Reader.join reader.unread reader.pieces

--| The reader after these bytes arrived. One that has finished stays as it
--| is.
def Http.ResponseReader.feed (reader: Http.ResponseReader) (bytes: Bytes): Http.ResponseReader :=
  match reader.stage with
    | Finished _ => reader
    | _ =>
      let fed :=
        { reader | pieces = [bytes, ..reader.pieces], count = reader.count + 1, size = reader.size + bytes.length }
      if fed.need ≤ fed.size then fed.look fed.joined
      else if Http.Reader.manyPieces ≤ fed.count then { fed | unread = fed.joined, pieces = [], count = 0 }
      else fed

--| The response, or why it isn't read, once that is known: `None` while
--| more bytes are needed.
def Http.ResponseReader.finished (reader: Http.ResponseReader): Option (Result Http.Response Text) :=
  match reader.stage with
    | Finished read => Some read
    | _ => None

--| What there is once the other side has closed the connection, in order:
--| the response, if that is how its body ends, and otherwise that it was
--| cut short.
def Http.ResponseReader.closed (reader: Http.ResponseReader): Result Http.Response Text := match reader.stage with
  | Finished read => read
  | ToClose response => Ok { response | body = reader.joined }
  | AtHead ({ status = None, interim = 0, .. }) _ if reader.size == 0 =>
    Err "the other side closed the connection without answering"
  | _ => Err "the other side closed the connection part-way through its answer"

--| The most bytes a reader takes before it has finished, whatever they are.
--| Each chunk of a body holds a byte at least, and has at most 12 round it.
def Http.ResponseReader.most (limits: Http.Limits): Nat := limits.headers + 13 * limits.body + 64

--| The response in `bytes`, everything a connection gave before it closed,
--| to a request made with `method`; or why it isn't one.
def Http.readResponse (method: Http.Method) (bytes: Bytes) (limits: Http.Limits := Http.Limits.default):
    Result Http.Response Text :=
  ((Http.ResponseReader.start method (limits := limits)).feed bytes).closed

--| Once finished, a reader's answer is its answer, whatever comes after.
theorem Http.ResponseReader.finishedStays ∀ (reader: Http.ResponseReader)
    (read: Result Http.Response Text) (bytes: Bytes)
    (over: reader.stage = Finished read):
    reader.feed bytes = reader :=
  match reader with | { stage = Finished _, .. } => byComputing

-- Tests

--| A reading in a line: the status, the headers and the body, or why not.
def Http.Tests.ResponseReader.line: (read: Result Http.Response Text) → Text
  | Err why => "refused: ${why}"
  | Ok response =>
    let headers := response.headers.entries.map (header => "${header.name}=${header.value}") |> .joinWith ";"
    "${response.status} [${headers}] ${response.body.toTextLossy}"

--| The reading of the answer to a GET: these lines, a blank one, and then
--| the body.
def Http.Tests.ResponseReader.reads (lines: List Text) (body: Text)
    (method: Http.Method := Http.Method.Get) (limits: Http.Limits := Http.Limits.default):
    Text :=
  Http.Tests.ResponseReader.line
    (Http.readResponse method (Text.concat (lines.map (++ "\r\n") ++ ["\r\n", body])).utf8 (limits := limits))

--| Whether a reader fed `pieces` one at a time says after each what one
--| fed the bytes so far at once says, both if more is to come and if the
--| connection closes there.
def Http.Tests.ResponseReader.agrees (pieces: List Bytes) (method: Http.Method) (limits: Http.Limits): Bool :=
  let start := Http.ResponseReader.start method (limits := limits)
  (pieces.foldLeft (True, start, Bytes.empty) (state piece =>
    let (good, reader, sofar) := state
    let fed := reader.feed piece
    let arrived := sofar.append piece
    let whole := start.feed arrived
    (good ∧ fed.finished == whole.finished ∧ fed.closed == whole.closed, fed, arrived))).fst

--| [`Http.Tests.ResponseReader.agrees`] for `text` cut in two at every
--| place, and into single bytes.
def Http.Tests.ResponseReader.agreesHoweverCut (text: Text)
    (method: Http.Method := Http.Method.Get) (limits: Http.Limits := Http.Limits.default):
    Bool :=
  let bytes := text.utf8
  (List.range 0 (bytes.length + 1)).all (at =>
    Http.Tests.ResponseReader.agrees [bytes.take at, bytes.drop at] method limits)
    ∧ Http.Tests.ResponseReader.agrees ((List.range 0 bytes.length).map (at => bytes.slice at (at + 1))) method limits

test "Http.readResponse: a body by its length, in chunks, and until the connection closes" :=
  [
    Http.Tests.ResponseReader.reads ["HTTP/1.1 200 OK", "Content-Type: text/plain", "Content-Length: 2"] "hi and more",
    Http.Tests.ResponseReader.reads
      ["HTTP/1.1 200 OK", "Transfer-Encoding: chunked"]
      "2\r\nhi\r\n3\r\n yo\r\n0\r\n\r\nmore",
    Http.Tests.ResponseReader.reads ["HTTP/1.1 200 OK", "connection: close"] "hi",
    Http.Tests.ResponseReader.reads ["HTTP/1.0 404 "] "no",
    Http.Tests.ResponseReader.reads ["HTTP/1.1 500 Oh\tdear", "content-length: 0"] "x"
  ]
    == ["200 [content-type=text/plain;content-length=2] hi", "200 [transfer-encoding=chunked] hi yo",
      "200 [connection=close] hi", "404 [] no", "500 [content-length=0] "]

test "Http.readResponse: HEAD, 204 and 304 have no body, whatever the headers say, and no limit on the one they speak of" :=
  let limits: Http.Limits := { body = 1 }
  let length := "content-length: 5"
  [
    Http.Tests.ResponseReader.reads ["HTTP/1.1 200 OK", length] "" (method := Http.Method.Head) (limits := limits),
    Http.Tests.ResponseReader.reads ["HTTP/1.1 200 OK", length] "" (method := Http.Method.Other "HEAD"),
    Http.Tests.ResponseReader.reads ["HTTP/1.1 200 OK"] "" (method := Http.Method.Head),
    Http.Tests.ResponseReader.reads ["HTTP/1.1 204 No Content"] "hello",
    Http.Tests.ResponseReader.reads
      ["HTTP/1.1 304 Not Modified", length, "content-encoding: gzip"]
      ""
      (limits := limits)
  ]
    == ["200 [content-length=5] ", "200 [content-length=5] ", "200 [] ", "204 [] ",
      "304 [content-length=5;content-encoding=gzip] "]

test "Http.readResponse: interim answers are skipped, up to four, and are never the answer" :=
  let interim := "HTTP/1.1 103 Early Hints\r\nlink: </a>; rel=preload\r\n\r\n"
  let reads := (before: Text) =>
    Http.Tests.ResponseReader.line
      (Http.readResponse Http.Method.Get "${before}HTTP/1.1 200 OK\r\ncontent-length: 2\r\n\r\nhi".utf8)
  [
    reads "HTTP/1.1 100 Continue\r\n\r\n",
    reads interim,
    reads (interim.repeat 4),
    reads (interim.repeat 5),
    reads "HTTP/1.1 101 Switching Protocols\r\nupgrade: x\r\n\r\n",
    reads "HTTP/1.1 100 Continue\r\ncontent-length: 1\r\n\r\nx",
    Http.Tests.ResponseReader.reads ["HTTP/1.1 100 Continue"] ""
  ]
    == ["200 [content-length=2] hi", "200 [content-length=2] hi", "200 [content-length=2] hi",
      "refused: over 4 interim answers", "refused: it changed to another protocol (101), which nobody asked for",
      "refused: an interim answer says that it has a body",
      "refused: the other side closed the connection part-way through its answer"]

test "Http.readResponse: headers that leave the body's end in doubt are refused" :=
  [
    ["content-length: 2", "content-length: 3"],
    ["content-length: 2, 2"],
    ["content-length: +2"],
    ["content-length: 2", "transfer-encoding: chunked"],
    ["transfer-encoding: chunked", "transfer-encoding: chunked"],
    ["transfer-encoding: gzip, chunked"],
    ["content_length: 2"],
    ["content-encoding: gzip", "content-length: 2"],
    ["content-length: 2", "content-length: 2"],
    ["content-encoding: Identity", "content-length: 2"]
  ].map
    (lines => (Http.Tests.ResponseReader.reads ["HTTP/1.1 200 OK", ..lines] "hi").startsWith "refused")
    == [True, True, True, True, True, True, True, True, False, False]
    ∧ Http.Tests.ResponseReader.reads ["HTTP/1.0 200 OK", "transfer-encoding: chunked"] "0\r\n\r\n"
      == "refused: an HTTP/1.0 answer has no Transfer-Encoding"

test "Http.readResponse: what isn't a head" :=
  ["", "<html>", "hello\r\n\r\n", "HTTP/2 200 OK\r\n\r\n", "HTTP/1.1  200 OK\r\n\r\n", "HTTP/1.1 200\r\n\r\n",
    "HTTP/1.1 20 OK\r\n\r\n", "HTTP/1.1 2000 OK\r\n\r\n", "HTTP/1.1 099 OK\r\n\r\n", "HTTP/1.1 600 OK\r\n\r\n",
    "HTTP/1.1 200 O\u{0}K\r\n\r\n", "\r\nHTTP/1.1 200 OK\r\n\r\n", "HTTP/1.1 200 OK\n\n",
    "HTTP/1.1 200 OK\r\na: b\n\r\n", "HTTP/1.1 200 OK\r\na: b\rc: d\r\n\r\n", "HTTP/1.1 200 OK\r\na: b\r\n c\r\n\r\n",
    "HTTP/1.1 200 OK\r\na : b\r\n\r\n", "HTTP/1.1 200 OK\r\n: b\r\n\r\n", "HTTP/1.1 200 OK\r\na\r\n\r\n",
    "HTTP/1.1 200 OK\r\na: b\r\n"].filter
    (text => (Http.readResponse Http.Method.Get text.utf8).isOk)
    == []

test "Http.readResponse: bad chunks, and a body cut short" :=
  let chunked := (body: Text) => Http.Tests.ResponseReader.reads ["HTTP/1.1 200 OK", "transfer-encoding: chunked"] body
  ["2\r\nhi", "2\r\nhi\r\n", "2;a=b\r\nhi\r\n0\r\n\r\n", "2\r\nhix\r\n0\r\n\r\n", "0\r\na: b\r\n\r\n", "2\nhi\n0\n\n",
    "-2\r\nhi\r\n0\r\n\r\n"].all
    (body => (chunked body).startsWith "refused")
    ∧ Http.Tests.ResponseReader.reads ["HTTP/1.1 200 OK", "content-length: 3"] "hi"
      == "refused: the other side closed the connection part-way through its answer"
    ∧ Http.Tests.ResponseReader.line (Http.readResponse Http.Method.Get Bytes.empty)
      == "refused: the other side closed the connection without answering"

test "Http.readResponse: the limits, met and passed by one, before the bytes over them are asked for" :=
  let limits: Http.Limits := { headers = 40, headerLines = 2, body = 3 }
  let reads := (lines: List Text) (body: Text) => Http.Tests.ResponseReader.reads lines body (limits := limits)
  let ok := "HTTP/1.1 200 OK" -- 17 bytes with its line end, and 2 more end the head
  let early :=
    (Http.ResponseReader.start Http.Method.Get (limits := limits)).feed
        "HTTP/1.1 200 OK\r\ncontent-length: 4\r\n\r\n".utf8
  [
    reads [ok, "a: ${"b".repeat 16}"] "abc",
    reads [ok, "a: ${"b".repeat 17}"] "abc",
    reads [ok, "a: 1", "b: 2", "c: 3"] "",
    reads [ok] "abcd",
    reads [ok, "content-length: 4"] "abcd",
    reads [ok, "transfer-encoding: chunked"] "2\r\nab\r\n2\r\ncd\r\n0\r\n\r\n"
  ]
    == ["200 [a=bbbbbbbbbbbbbbbb] abc", "refused: the answer's headers are over 40 bytes",
      "refused: the answer has over 2 header lines", "refused: the body is over 3 bytes",
      "refused: the body is over 3 bytes", "refused: the answer's headers are over 40 bytes"]
    ∧ early.finished == Some (Err "the body is over 3 bytes")
    ∧ Http.Tests.ResponseReader.reads
      [ok, "transfer-encoding: chunked"]
      "2\r\nab\r\n2\r\ncd\r\n0\r\n\r\n"
      (limits := { body = 3 })
      == "refused: the body is over the limit"

test "Http.ResponseReader: however the bytes are cut, it says the same after each piece" :=
  let small: Http.Limits := { headers = 60, headerLines = 2, body = 5 }
  let ok := "HTTP/1.1 200 OK\r\n"
  let texts := [
    "${ok}content-length: 5\r\n\r\nhello, more",
    "${ok}transfer-encoding: chunked\r\n\r\n2\r\nhe\r\n3\r\nllo\r\n0\r\n\r\nmore",
    "${ok}transfer-encoding: chunked\r\n\r\n2\r\nhe\r\n4\r\nllo!\r\n0\r\n\r\n",
    "${ok}\r\nhello",
    "${ok}\r\nhello, more",
    "HTTP/1.1 100 Continue\r\n\r\n${ok}content-length: 1\r\n\r\nx",
    "HTTP/1.1 100 Continue\r\n\r\nHTTP/1.1 204 None\r\na: b\r\n\r\nx",
    "${ok}a: b\r\nc: d\n\r\n",
    "${ok}a: b\r\nc: d\r\ne: f\r\n\r\n",
    "${ok}${"a".repeat 50}",
    "<!DOCTYPE html>\r\n"
  ]
  texts.all (text =>
    Http.Tests.ResponseReader.agreesHoweverCut text
      ∧ Http.Tests.ResponseReader.agreesHoweverCut text (limits := small)
      ∧ Http.Tests.ResponseReader.agreesHoweverCut text (method := Http.Method.Head))

test "Http.ResponseReader: a body that comes a byte at a time is kept in few pieces" :=
  let start := (Http.ResponseReader.start Http.Method.Get).feed "HTTP/1.1 200 OK\r\ncontent-length: 1500\r\n\r\n".utf8
  let fed := (List.replicate 1499 "x".utf8).foldLeft start (.feed)
  fed.pieces.length < Http.Reader.manyPieces
    ∧ fed.finished.isNone
    ∧ (fed.feed "y".utf8).finished == Some ((fed.feed "yz".utf8).closed)
    ∧ ((fed.feed "y".utf8).closed.map (.body.length)) == Ok 1500

test "Http.readResponse: what Http.Response.toBytes writes is read back" :=
  let image := Http.okBytes "image/png" (Bytes.fromNats [137, 0, 13, 10])
  let responses := [
    Http.ok "héllo",
    Http.noContent,
    image,
    Http.Response.empty Http.Status.unauthorized,
    (Http.okText "text/plain" "a\r\n\r\nb").withHeader "x-note" "a: b, c"
  ]
  responses.all (response =>
    [True, False].all (close =>
      match Http.readResponse Http.Method.Get (response.toBytes (method := Http.Method.Get) (close := close)) with
        | Ok read =>
          read.status == response.status
            ∧ read.body == response.body
            ∧ read.headers.entries.filter (header => ¬Http.Header.framing header.name) == response.headers.entries
        | Err _ => False)
      ∧ (Http.readResponse Http.Method.Head (response.toBytes (method := Http.Method.Head) (close := True))).map
        (read => (read.status, read.body))
        == Ok (response.status, Bytes.empty))
