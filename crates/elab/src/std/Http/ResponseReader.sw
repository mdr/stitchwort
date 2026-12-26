import Http.Wire.Framing (Length, Chunked)
import Http.ResponseReader.Ending (NoBody, Counted, InChunks, AtClose)
import Http.ResponseReader.Took (Another, Headed)
import Http.ResponseReader.Looked (Waiting, Stopped, Ended)
import Http.ResponseReader.Place (AtSize, AfterSize, AtData)
import Http.ResponseReader.Stepped (Onward, Wanting, Last, Broken)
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
--| status line without its three digits, or with something other than a
--| space after them, or with a status outside 100 to 599; a line that ends
--| without a carriage return; a header folded onto a second line, with a
--| blank before its colon or with a control byte; a length or an encoding
--| that isn't UTF-8, or that is named with an underscore (`content_length`);
--| `transfer-encoding` in an HTTP/1.0 answer; a head over its limit, in
--| bytes or in lines (32 KiB and 100 unless the limits say otherwise), or a
--| body over its own; and a body that was packed (`content-encoding: gzip`),
--| since nothing here unpacks one.
--|
--| **Read past, or read loosely**, since real servers send them and none
--| changes where the body ends:
--|
--| - A chunk's extensions (`5;name=value`) are ignored, and the trailers after
--|   the last chunk are read as header lines are and dropped: they never
--|   join the response's headers (RFC 9112 §7.1.1, §7.1.2). Together they may
--|   have as many bytes as the head, and the trailers as many lines.
--| - A header's value that isn't UTF-8 has U+FFFD for each part that isn't,
--|   and for each character that some programs end a line at
--|   ([`Http.breaksLine`]).
--| - A status line may end at its three digits.
--|
--| The server's reader of requests ([`Http.read`]) takes none of these.
--|
--| **Interim responses**, those from 100 to 199, are skipped, at most four
--| of them, and are never the answer. One that says it has a body is
--| refused, and so is a 101: it says that what follows isn't HTTP.
--|
--| Bytes after the response are never looked at.
--|
--| What [`Http.Response.toBytes`] writes is read back as it was sent:
--| [`Http.Response.readBack`].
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
--| how many of those there were. After the last chunk of a body the
--| trailers are read as a head too, one whose lines are dropped: `whole` is
--| then the response, which they end.
type Http.ResponseReader.Head = {
  status: Option (Nat, Bool) := None,
  headers: List Http.Header := [],
  count: Nat := 0,
  left: Nat,
  interim: Nat := 0,
  whole: Option Http.Response := None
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
    ((line.length == 12 ∨ (line.slice 12 13) == " ".utf8) ∧ 100 ≤ code ∧ code ≤ 599)
    (Http.Wire.no 502 "the status is three digits, 100 to 599, and then a space")
  Throw.ensure
    ((line.drop 13).toList.all (byte => (32 ≤ byte.value ∧ byte.value ≠ 127) ∨ byte.value == 9))
    (Http.Wire.no 502 "the status line has a control byte")
  (code, old)

--| One header line of a response, without its line end, by the request
--| reader's rules ([`Http.Wire.header`]) but for the value's characters: what
--| isn't UTF-8 in it, and what [`Http.breaksLine`], is U+FFFD. A length and
--| an encoding are held to the rules, since they say where the body ends.
def Http.ResponseReader.header (line: Bytes): {Throw Http.Refusal} Http.Header :=
  let (name, rest) := line.span Http.Wire.isToken
  if name.toAsciiLower ∈ ["content-length".utf8, "transfer-encoding".utf8] ∨ ¬rest.startsWith ":".utf8 then
    Http.Wire.header line
  else
    let value := (rest.drop 1).toTextLossy.toList.map (char => if Http.breaksLine char then '\u{fffd}' else char)
    Http.Wire.header (Bytes.concat [name, ":".utf8, (Text.fromList value).utf8])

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
        Another { head | headers = [Http.ResponseReader.header line, ..head.headers], count = head.count + 1 }
      else
        let headers: Http.Headers := { entries = head.headers.reverse }
        match (head.whole, Http.Status.parse code) with
          | (Some response, _) => Headed response NoBody
          | (None, Some status) =>
            Headed { status, headers, body = Bytes.empty } (Http.ResponseReader.ending limits silent old status headers)
          | (None, None) =>
            Throw.ensure (code ≠ 101) (Http.Wire.no 502 "it changed to another protocol (101), which nobody asked for")
            Throw.ensure
              ((headers.getAll "content-length").isEmpty ∧ (headers.getAll "transfer-encoding").isEmpty)
              (Http.Wire.no 502 "an interim answer says that it has a body")
            Throw.ensure
              (head.interim < Http.ResponseReader.mostInterim)
              (Http.Wire.no 502 "over ${Http.ResponseReader.mostInterim} interim answers")
            Another { left = head.left, interim = head.interim + 1 }

--| What the bytes so far hold of the head: not all of it (the lines read,
--| and the bytes of the line that hasn't ended), a refusal and the lines
--| before it, or the head of
--| the final response and the bytes after it.
type Http.ResponseReader.Looked =
  | Waiting (head: Http.ResponseReader.Head) (unread: Bytes)
  | Stopped (head: Http.ResponseReader.Head) (why: Text)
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
      if head.left < bytes.length then Stopped head "the answer's headers are over ${limits.headers} bytes"
      else Waiting head bytes
    | Some at =>
      if ¬(bytes.take at).endsWith "\r".utf8 then Stopped head "a line of the answer ends with a bare line feed"
      else
        match Throw.toResult (() => Http.ResponseReader.take limits silent head (bytes.take (at - 1))) with
          | Err refusal => Stopped head refusal.reason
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

-- Chunks

--| Where in a chunk the reader is: at its size, after the size's digits (at
--| its extensions, in them, or at the line's end), or at its bytes.
type Http.ResponseReader.Place =
  | AtSize
  | AfterSize (size: Nat)
  | AtData (size: Nat)

--| The chunks read so far: the place in the one being read, how many bytes
--| the body may still have, how many the extensions and trailers may still
--| have, and the body in pieces, newest first. The `recent` ones, `count` of
--| them, are chunks as they came, and are joined into one of the `older`
--| when they are many, since a piece costs far more to keep than a byte.
type Http.ResponseReader.Chunks = {
  place: Http.ResponseReader.Place := AtSize,
  left: Nat,
  spare: Nat,
  recent: List Bytes := [],
  count: Nat := 0,
  older: List Bytes := []
}

--| The chunks with one more, whole, and at the next one's size.
def Http.ResponseReader.Chunks.with (chunks: Http.ResponseReader.Chunks) (bytes: Bytes): Http.ResponseReader.Chunks :=
  let next := { chunks | place = AtSize, left = chunks.left - bytes.length }
  if chunks.count + 1 < Http.Reader.manyPieces then
    { next | recent = [bytes, ..chunks.recent], count = chunks.count + 1 }
  else { next | recent = [], count = 0, older = [Bytes.concat [bytes, ..chunks.recent].reverse, ..chunks.older] }

--| The body so far.
def Http.ResponseReader.Chunks.body (chunks: Http.ResponseReader.Chunks): Bytes :=
  Bytes.concat (chunks.recent ++ chunks.older).reverse

--| What one look at the bytes makes of the chunks: on, past `used` bytes; not
--| before there are `need` bytes, not counting `used` of these; past the
--| last chunk's size line; or a refusal.
type Http.ResponseReader.Stepped =
  | Onward (chunks: Http.ResponseReader.Chunks) (used: Nat)
  | Wanting (chunks: Http.ResponseReader.Chunks) (used need: Nat)
  | Last (chunks: Http.ResponseReader.Chunks) (used: Nat)
  | Broken (why: Text)

--| One look at `bytes` from the chunks' place on. Each byte of an extension
--| is looked at once, however they are cut.
def Http.ResponseReader.Chunks.step (chunks: Http.ResponseReader.Chunks) (bytes: Bytes): Http.ResponseReader.Stepped :=
  match chunks.place with
    | AtSize =>
      let digits := ((bytes.take 9).span Byte.isHexDigit).fst
      match (digits.toNatHex (maxDigits := 8), bytes.get digits.length) with
        | (Some size, Some next) =>
          if next.value ≠ 13 ∧ next.value ≠ 59 then
            Broken "a chunk's size is hexadecimal digits and then a line end or a semicolon"
          else if chunks.left < size then Broken "the body is over the limit"
          else Onward { chunks | place = AfterSize size } digits.length
        | (_, None) if digits.length < 9 => Wanting chunks 0 0
        | _ =>
          Broken
            (if digits.length == 9 then "a chunk is over 8 hexadecimal digits long"
             else "a chunk's size is hexadecimal digits and then a line end or a semicolon")
    | AfterSize size =>
      let extension :=
        ((bytes.take (chunks.spare + 1)).span (byte => byte.value == 9 ∨ (32 ≤ byte.value ∧ byte.value ≠ 127))).fst
      let used := extension.length
      let after := bytes.slice used (used + 2)
      let now := { chunks | spare = chunks.spare - used }
      if chunks.spare < used then Broken "the chunks' extensions are over the limit"
      else if after == Http.Wire.crlf then
        if size == 0 then Last now (used + 2) else Onward { now | place = AtData size } (used + 2)
      else if after.isEmpty ∨ after == "\r".utf8 then Wanting now used 0
      else Broken "a chunk's size line has a control byte or a bare line end"
    | AtData size =>
      if bytes.length < size + 2 then Wanting chunks 0 (size + 2)
      else if bytes.slice size (size + 2) == Http.Wire.crlf then Onward (chunks.with (bytes.take size)) (size + 2)
      else Broken "a chunk's bytes are followed by a line end"

--| The chunks in `bytes`, as far as they go: the last look, which isn't an
--| `Onward`, and the bytes it was at.
@[tailrec]
def Http.ResponseReader.Chunks.read (chunks: Http.ResponseReader.Chunks) (bytes: Bytes):
    (Http.ResponseReader.Stepped, Bytes)
    decreasing bytes.length
:=
  match chunks.step bytes with
    | Onward next used =>
      -- Always so: going on takes a byte at least.
      if some: 0 < used ∧ 0 < bytes.length then
        next.read (bytes.drop used) [decreasing := arithmetic [Bytes.lengthDrop bytes used, some.left, some.right]]
      else (Wanting next 0 0, bytes)
    | stopped => (stopped, bytes)

--| Where a reader is: in the head (and how many of its unread bytes hold no
--| line end), in a body of known length, in chunks, in a body that ends when the
--| connection does, or finished, with the response or why there is none.
type Http.ResponseReader.Stage =
  | AtHead (head: Http.ResponseReader.Head) (searched: Nat)
  | ToLength (response: Http.Response) (count: Nat)
  | ToLastChunk (response: Http.Response) (chunks: Http.ResponseReader.Chunks)
  | ToClose (response: Http.Response)
  | Finished (read: Result Http.Response Text)

--| Where the reading of one response has got to. It performs nothing:
--| whoever has the connection feeds it what arrives
--| ([`Http.ResponseReader.feed`]) until it is finished
--| ([`Http.ResponseReader.finished`]), or the other side closes
--| ([`Http.ResponseReader.closed`]).
--|
--| It keeps its place, so a byte is read once, however they are cut. (What
--| is held of a header line that hasn't ended is copied for each piece that
--| arrives, and a body for every [`Http.Reader.manyPieces`] of them.) Bytes not read yet are `unread` and then `pieces`, newest
--| first, `size` in all, and are looked at once there are `need` of them.
--| `seen` is the status of a response that was refused, if its status line
--| was read.
type Http.ResponseReader = {
  limits: Http.Limits,
  silent: Bool,
  stage: Http.ResponseReader.Stage,
  seen: Option Http.Status := None,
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

--| The reader finished, with a response of this status refused.
def Http.ResponseReader.refusing (reader: Http.ResponseReader) (seen: Option Http.Status) (why: Text):
    Http.ResponseReader :=
  { reader.over (Err why) | seen }

--| What the reader makes of `bytes`, all it holds, past the head.
def Http.ResponseReader.lookBody (reader: Http.ResponseReader) (stage: Http.ResponseReader.Stage) (bytes: Bytes):
    Http.ResponseReader :=
  match stage with
    | ToLength response count =>
      if bytes.length < count then reader.holding stage bytes count
      else reader.over (Ok { response | body = bytes.take count })
    | ToLastChunk response chunks =>
      match chunks.read bytes with
        | (Wanting now used need, at) => reader.holding (ToLastChunk response now) (at.drop used) need
        | (Broken why, _) => reader.refusing (Some response.status) why
        | (Last now used, at) =>
          -- The line that ends the trailers is no part of their limit.
          let trailers: Http.ResponseReader.Head := {
            status = Some (response.status.code, False),
            left = now.spare + 2,
            whole = Some { response | body = now.body }
          }
          match Http.ResponseReader.lines reader.limits reader.silent trailers 0 (at.drop used) with
            | Waiting reached unread => reader.holding (AtHead reached unread.length) unread 0
            | Stopped _ why => reader.refusing (Some response.status) why
            | Ended whole _ _ => reader.over (Ok whole)
        | (Onward now used, at) => reader.holding (ToLastChunk response now) (at.drop used) 0
    | ToClose response =>
      let most := reader.limits.body
      if most < bytes.length then reader.refusing (Some response.status) "the body is over ${most} bytes"
      else reader.holding stage bytes (most + 1)
    | _ => reader

--| What the reader makes of `bytes`, all it holds.
def Http.ResponseReader.look (reader: Http.ResponseReader) (bytes: Bytes): Http.ResponseReader :=
  let AtHead head searched := reader.stage else reader.lookBody reader.stage bytes
  match Http.ResponseReader.lines reader.limits reader.silent head searched bytes with
    | Waiting reached unread => reader.holding (AtHead reached unread.length) unread 0
    | Stopped reached why =>
      -- An interim answer's status isn't the answer's.
      reader.refusing (reached.status.flatMap ((code, _) => Http.Status.parse code)) why
    | Ended response ending after =>
      match ending with
        | NoBody => reader.over (Ok response)
        | Counted count => reader.lookBody (ToLength response count) after
        | InChunks =>
          reader.lookBody (ToLastChunk response { left = reader.limits.body, spare = reader.limits.headers }) after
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

--| The status of the response, once its headers have ended, or of one that
--| was refused, if its status line was read. An interim response's isn't it.
def Http.ResponseReader.status (reader: Http.ResponseReader): Option Http.Status := match reader.stage with
  | AtHead head _ => head.whole.map (.status)
  | ToLength response _ => Some response.status
  | ToLastChunk response _ => Some response.status
  | ToClose response => Some response.status
  | Finished (Ok response) => Some response.status
  | Finished (Err _) => reader.seen

--| What there is once the other side has closed the connection, in order:
--| the response, if that is how its body ends, and otherwise that it was
--| cut short.
def Http.ResponseReader.closed (reader: Http.ResponseReader): Result Http.Response Text := match reader.stage with
  | Finished read => read
  | ToClose response => Ok { response | body = reader.joined }
  | AtHead ({ status = None, interim = 0, .. }) _ if reader.size == 0 =>
    Err "the other side closed the connection without answering"
  | _ => Err "the other side closed the connection part-way through its answer"

--| The most bytes a reader takes before it has finished, whatever they are:
--| the head's limit; for each byte of the body 13, since a chunk holds one
--| at least and has at most 12 round it (8 digits and two line ends); the
--| head's limit again, which is all that the chunks' extensions and the
--| trailers may have between them; and 64 for the last chunk's size line,
--| the line that ends the trailers and the byte that passes a limit, which
--| are 13 at most.
def Http.ResponseReader.most (limits: Http.Limits): Nat := 2 * limits.headers + 13 * limits.body + 64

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
  ["", "<html>", "hello\r\n\r\n", "HTTP/2 200 OK\r\n\r\n", "HTTP/1.1  200 OK\r\n\r\n", "HTTP/1.1 200\tOK\r\n\r\n",
    "HTTP/1.1 20\r\n\r\n", "HTTP/1.1 20 OK\r\n\r\n", "HTTP/1.1 2000 OK\r\n\r\n", "HTTP/1.1 099 OK\r\n\r\n",
    "HTTP/1.1 600 OK\r\n\r\n", "HTTP/1.1 200 O\u{0}K\r\n\r\n", "\r\nHTTP/1.1 200 OK\r\n\r\n", "HTTP/1.1 200 OK\n\n",
    "HTTP/1.1 200 OK\r\na: b\n\r\n", "HTTP/1.1 200 OK\r\na: b\rc: d\r\n\r\n", "HTTP/1.1 200 OK\r\na: b\r\n c\r\n\r\n",
    "HTTP/1.1 200 OK\r\na : b\r\n\r\n", "HTTP/1.1 200 OK\r\n: b\r\n\r\n", "HTTP/1.1 200 OK\r\na\r\n\r\n",
    "HTTP/1.1 200 OK\r\na: b\r\n"].filter
    (text => (Http.readResponse Http.Method.Get text.utf8).isOk)
    == []

test "Http.readResponse: bad chunks, and a body cut short" :=
  let chunked := (body: Text) => Http.Tests.ResponseReader.reads ["HTTP/1.1 200 OK", "transfer-encoding: chunked"] body
  ["2\r\nhi", "2\r\nhi\r\n", "2 \r\nhi\r\n0\r\n\r\n", "2;a\nhi\r\n0\r\n\r\n", "2;a\rb\r\nhi\r\n0\r\n\r\n",
    "2;\u{0}\r\nhi\r\n0\r\n\r\n", ";a\r\n\r\n", "000000002\r\nhi\r\n0\r\n\r\n", "2\r\nhix\r\n0\r\n\r\n",
    "0\r\na : b\r\n\r\n", "0\r\na: b\r\n", "0\r\n b\r\n\r\n", "2\nhi\n0\n\n", "-2\r\nhi\r\n0\r\n\r\n"].all
    (body => (chunked body).startsWith "refused")
    ∧ Http.Tests.ResponseReader.reads ["HTTP/1.1 200 OK", "content-length: 3"] "hi"
      == "refused: the other side closed the connection part-way through its answer"
    ∧ Http.Tests.ResponseReader.line (Http.readResponse Http.Method.Get Bytes.empty)
      == "refused: the other side closed the connection without answering"

test "Http.readResponse: a chunk's extensions are ignored, and trailers dropped, never among the headers" :=
  let chunked := (body: Text) => Http.Tests.ResponseReader.reads ["HTTP/1.1 200 OK", "transfer-encoding: chunked"] body
  ["2;x=y\r\nhi\r\n0\r\n\r\n", "2;x=\"a;\tb\";é\r\nhi\r\n0;z\r\n\r\n",
        "2\r\nhi\r\n0\r\nexpires: 0\r\ncontent-length: 9\r\n\r\nmore"].map chunked
    == List.replicate 3 "200 [transfer-encoding=chunked] hi"

test "Http.readResponse: extensions and trailers together may have as many bytes as the head, and trailers as many lines" :=
  let limits: Http.Limits := { headers = 47, headerLines = 2 }
  let reads := (body: Text) =>
    Http.Tests.ResponseReader.reads ["HTTP/1.1 200 OK", "transfer-encoding: chunked"] body (limits := limits)
  let ends := (body: Text) => (reads body).startsWith "200"
  -- An extension of 40 bytes leaves 7, a trailer of 5 with its line end.
  let long := "2;${"x".repeat 39}\r\nhi\r\n0\r\n"
  [
    ends "${long}a: bcd\r\n\r\n",
    ends "${long}a: b\r\n\r\n",
    ends "2;${"x".repeat 46}\r\nhi\r\n0\r\n\r\n",
    ends "2;${"x".repeat 47}\r\nhi\r\n0\r\n\r\n",
    ends "1;${"x".repeat 23}\r\nh\r\n1;${"x".repeat 23}\r\ni\r\n0\r\n\r\n",
    ends "0\r\na: b\r\nc: d\r\n\r\n",
    ends "0\r\na: b\r\nc: d\r\ne: f\r\n\r\n"
  ]
    == [False, True, True, False, False, True, False]

test "Http.read: a request's chunk extensions and trailers are refused, as they were" :=
  let read := (body: Text) =>
    match Http.read "POST / HTTP/1.1\r\nhost: a\r\ntransfer-encoding: chunked\r\n\r\n${body}".utf8 with
      | (Http.Reading.Complete _ _, _) => "read"
      | (Http.Reading.Refused refusal, _) => "${refusal.status}"
      | (Http.Reading.More, _) => "more"
  ["2\r\nhi\r\n0\r\n\r\n", "2;x=y\r\nhi\r\n0\r\n\r\n", "2\r\nhi\r\n0\r\na: b\r\n\r\n"].map read
    == ["read", "400", "400"]

test "Http.readResponse: a status line with nothing after the code, and header values that aren't UTF-8" :=
  let read := (before: Text) (value: List Nat) (after: Text) =>
    Http.Tests.ResponseReader.line
      (Http.readResponse Http.Method.Get (Bytes.concat [before.utf8, Bytes.fromNats value, after.utf8]))
  [
    read "HTTP/1.1 200\r\ncontent-length: 2\r\n\r\nhi" [] "",
    read "HTTP/1.1 204\r\nx: caf" [233] "\r\n\r\n",
    read "HTTP/1.1 204\r\nx: a" [194, 133, 226, 128, 168] "b\r\n\r\n",
    read "HTTP/1.1 204\r\nx: a" [233, 0] "\r\n\r\n",
    read "HTTP/1.1 200\r\ncontent-length: 2" [233] "\r\n\r\nhi",
    read "HTTP/1.1 200\r\nTransfer-Encoding: chunked" [160] "\r\n\r\n0\r\n\r\n",
    read "HTTP/1.1 200\r\ncontent-encoding: identity" [160] "\r\n\r\nhi"
  ].map
    (said => if said.startsWith "refused" then "refused" else said)
    == ["200 [content-length=2] hi", "204 [x=caf\u{fffd}] ", "204 [x=a\u{fffd}\u{fffd}b] ", "refused", "refused",
      "refused", "refused"]

test "Http.ResponseReader: a body in many chunks of one byte is kept in few pieces" :=
  let start :=
    (Http.ResponseReader.start Http.Method.Get).feed "HTTP/1.1 200 OK\r\ntransfer-encoding: chunked\r\n\r\n".utf8
  let fed := start.feed ("1\r\nx\r\n".repeat 2100).utf8
  let kept := match fed.stage with
    | ToLastChunk _ chunks => (chunks.recent.length, chunks.older.length)
    | _ => (0, 0)
  kept == (52, 2)
    ∧ ((fed.feed "1\r\ny\r\n0\r\n\r\n".utf8).closed.map (.body.toTextLossy)) == Ok ("x".repeat 2100 ++ "y")

test "Http.ResponseReader.most: an answer that comes a byte at a time, as long as one can be, is read within it" :=
  let limits: Http.Limits := { headers = 60, headerLines = 9, body = 4 }
  let head := "HTTP/1.1 200 OK\r\ntransfer-encoding: chunked\r\na: bcdefghi\r\n\r\n"
  let text := "${head}${"00000001;x\r\na\r\n".repeat 4}00000000;x\r\n${"t: ${"u".repeat 45}"}\r\n\r\n"
  head.length == 60
    ∧ (Http.readResponse Http.Method.Get text.utf8 (limits := limits)).map (.body.toTextLossy) == Ok "aaaa"
    ∧ (Http.readResponse Http.Method.Get (text.replace "u\r\n\r\n" "uu\r\n\r\n").utf8 (limits := limits)).isErr
    ∧ text.length ≤ Http.ResponseReader.most limits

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
    "${ok}transfer-encoding: chunked\r\n\r\n2;a=b\r\nhe\r\n1;\r\nl\r\n0;c\r\na: b\r\nc: d\r\n\r\nmore",
    "${ok}transfer-encoding: chunked\r\n\r\n2;a\rb\r\nhe\r\n0\r\n\r\n",
    "${ok}transfer-encoding: chunked\r\n\r\n0\r\na: b\r\nc: d\r\ne: f\r\n\r\n",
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
