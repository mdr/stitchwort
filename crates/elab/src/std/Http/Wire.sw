import Http.Reading (More, Complete, Refused)
import Http.Wire.Framing (Length, Chunked)
import Http.Wire.Chunks (Wait, Whole, Bad)

--| HTTP/1.1 as bytes: reading a request from what a connection has sent,
--| and writing a response. No network is in it: a connection's bytes go
--| in as [`Bytes`] and come out as `Bytes`.
--|
--|   import Std (Bytes, Http)
--|   import Std.Http.Reading (More, Complete, Refused)
--|
--|   match Http.read received with
--|     | (Complete request close, rest) => (respond request).toBytes (method := request.method) (close := close)
--|     | (Refused refusal, _) => refusal.toResponse.toBytes (method := Get) (close := True)
--|     | (More, _) => Bytes.empty
--|
--| The reader is strict: wherever two programs could disagree about where
--| a request ends, it refuses the request rather than choosing a reading,
--| and the connection is to be closed, since where the next request starts
--| is what was in doubt. So a length given twice or beside
--| `Transfer-Encoding`, a line that ends without a carriage return, a
--| header folded onto a second line, a blank before a header's colon and a
--| missing or repeated `Host` are each a 400.
-- docs/proposals/http.md §2 and §3.1 are the design; first-service.md
-- step 4 is the stage.

--| The sizes a request may have. Past one, the request is refused: a long
--| request line with 414 (501 when it is the method that is long), too
--| many or too long headers with 431, a long body with 413.
type Http.Limits = {
  requestLine: Nat := 8192,
  headers: Nat := 32768,
  headerLines: Nat := 100,
  body: Nat := 1048576
}

--| A request line of 8,192 bytes, 32 KiB of headers on 100 lines, and a
--| body of 1 MiB.
def Http.Limits.default: Http.Limits := {}

--| Why a request wasn't read: the status to answer with, and a sentence
--| for whoever is at the other end.
type Http.Refusal = { status: Http.Status, reason: Text }

--| The answer to a refused request: the status and the reason, in the
--| shape every error has ([`Http.ApiError`]).
def Http.Refusal.toResponse (refusal: Http.Refusal): Http.Response := Http.ApiError.toResponse {
  status = refusal.status,
  code = "unreadable_request",
  message = refusal.reason,
  details = Json.JNull
}

--| What the bytes so far hold: not yet a whole request, a request (and
--| whether the connection closes after its answer: the client asked, or
--| speaks HTTP/1.0), or one that is refused.
type Http.Reading =
  | More
  | Complete (request: Http.Request) (close: Bool)
  | Refused (refusal: Http.Refusal)

--| The method a request line's token names. Methods are case-sensitive:
--| `get` is `Other "get"`.
def Http.Method.parse (token: Text): Http.Method :=
  if token == "GET" then Http.Method.Get
  else if token == "HEAD" then Http.Method.Head
  else if token == "POST" then Http.Method.Post
  else if token == "PUT" then Http.Method.Put
  else if token == "PATCH" then Http.Method.Patch
  else if token == "DELETE" then Http.Method.Delete
  else if token == "OPTIONS" then Http.Method.Options
  else Http.Method.Other token

--| The refusal with this status code.
def Http.Wire.no (code: Nat) [auto final: 200 ≤ code ∧ code ≤ 599] (reason: Text): Http.Refusal :=
  { status = Http.Status.of code, reason }

--| RFC 9110 §5.6.2's `tchar`: what a method or a header's name is made of.
def Http.Wire.isToken (byte: Byte): Bool :=
  let b := byte.value
  (97 ≤ b ∧ b ≤ 122)
    ∨ (65 ≤ b ∧ b ≤ 90)
    ∨ (48 ≤ b ∧ b ≤ 57)
    ∨ b == 45
    ∨ b == 33
    ∨ (35 ≤ b ∧ b ≤ 39)
    ∨ b == 42
    ∨ b == 43
    ∨ b == 46
    ∨ (94 ≤ b ∧ b ≤ 96)
    ∨ b == 124
    ∨ b == 126

def Http.Wire.crlf: Bytes := "\r\n".utf8

theorem Http.Wire.crlfLength: Http.Wire.crlf.length = 2 := byComputing

-- The target

--| A target cut into the host it names, if it is in the absolute form
--| (`http://host/path`, RFC 9112 §3.2.2), and the rest in origin form. The
--| host (with its port, and anything else before the path) ends at the
--| first `/`, `?` or `#` (RFC 3986 §3.2); with no path before a query, the
--| path is `/`.
def Http.Wire.originForm (target: Bytes): (Option Bytes, Bytes) :=
  let lower := (target.take 8).toAsciiLower
  let afterScheme :=
    if lower.startsWith "http://".utf8 then Some 7
    else if lower.startsWith "https://".utf8 then Some 8
    else None
  match afterScheme with
    | Some from =>
      let (host, afterHost) := (target.drop from).span (byte => byte.value ≠ 47 ∧ byte.value ≠ 63 ∧ byte.value ≠ 35)
      (Some host, if afterHost.startsWith "/".utf8 then afterHost else Bytes.append "/".utf8 afterHost)
    | None => (None, target)

--| Whether `char` is a hexadecimal digit, in either case.
def Http.Wire.isHexChar (char: Char): Bool := char.isAsciiDigit ∨ char ∈ "abcdefABCDEF".toList

--| Whether `text` is what RFC 3986 §3.2.2 calls a registered name: letters,
--| digits, `-._~!$&'()*+,;=`, and `%` with two hexadecimal digits.
def Http.Wire.isRegName: (text: List Char) → Bool
  | [] => True
  | ['%', high, low, ..rest] => Http.Wire.isHexChar high ∧ Http.Wire.isHexChar low ∧ Http.Wire.isRegName rest
  | [char, ..rest] => (char.isAsciiAlphanumeric ∨ char ∈ "-._~!$&'()*+,;=".toList) ∧ Http.Wire.isRegName rest

--| Whether `value` can be a `Host` header: a registered name, an IPv4
--| address or an IPv6 address in square brackets, then perhaps a colon and
--| a port's digits, and nothing else (RFC 9110 §7.2: `uri-host [ ":" port
--| ]`). So no blank, slash, `@` or second host, which a service building a
--| link from its host would otherwise copy.
def Http.Wire.isHost (value: Text): Bool :=
  let portOk := (rest: Text) => rest == "" ∨ (rest.startsWith ":" ∧ (rest.drop 1).all (.isAsciiDigit))
  match value with
    | "[" ++ bracketed =>
      match bracketed.splitOnce "]" with
        | Some (address, rest) =>
          address != "" ∧ address.all (char => Http.Wire.isHexChar char ∨ char == ':' ∨ char == '.') ∧ portOk rest
        | None => False
    | _ =>
      match value.splitOnce ":" with
        | Some (name, port) => Http.Wire.isRegName name.toList ∧ port.all (.isAsciiDigit)
        | None => Http.Wire.isRegName value.toList

--| A request's target as its path segments and its query pairs
--| ([`Http.Target.read`]), or the 400 that says why it has none.
def Http.Wire.target (origin: Bytes): {Throw Http.Refusal} (List Text, List (Text, Text)) :=
  Throw.mapError (reason => Http.Wire.no 400 reason) (() => Http.Target.read origin)

-- The head

--| One header line, without its line end. A line that starts with a blank
--| (a folded header) or has a blank before its colon has no name where one
--| is needed (RFC 9112 §5.1, §5.2).
def Http.Wire.header (line: Bytes): {Throw Http.Refusal} Http.Header :=
  let (name, rest) := line.span Http.Wire.isToken
  Throw.ensure (¬name.isEmpty) (Http.Wire.no 400 "a header line starts with the header's name")
  Throw.ensure (rest.startsWith ":".utf8) (Http.Wire.no 400 "a header's name is followed at once by a colon")
  let header := match (name.toText, (rest.drop 1).trimBlanks.toText) with
    | (Some key, Some value) => Http.Header.parse key value
    | _ => None
  let read :=
    header.orThrow (Http.Wire.no 400 "a header's value has a control byte, a bare line end or bytes that aren't UTF-8")
  Throw.ensure (¬read.value.any Http.breaksLine) (Http.Wire.no 400 "a header's value has a line-breaking character")
  Throw.ensure
    (¬(read.name.contains "_" ∧ Http.Header.framing (read.name.replace "_" "-")))
    (Http.Wire.no 400 "a header named as a length or encoding header, with an underscore")
  read

--| The request headers that hold one value and so come at most once: those
--| RFC 9110 defines without a list (its Appendix A; §5.3 lets a sender
--| repeat only a header defined as a list), and `cookie`, which only
--| HTTP/2 may split and which is joined again before HTTP/1.1 (RFC 9113
--| §8.2.3). Two of one are refused: a proxy that checks the first and a
--| service that reads the second would disagree. `host` and
--| `content-length` have rules of their own.
def Http.Wire.once: List Text := ["authorization", "content-location", "content-range", "content-type", "cookie",
  "date", "from", "if-modified-since", "if-range", "if-unmodified-since", "max-forwards", "proxy-authorization",
  "range", "referer", "user-agent"]

--| How a request says where its body ends.
type Http.Wire.Framing = | Length (bytes: Nat) | Chunked

--| Where the body ends, from the headers. A length beside an encoding, or
--| two lengths that differ, is how a proxy and a server come to disagree
--| about where a request ends, so both are refused (RFC 9112 §6.3).
def Http.Wire.framing (limits: Http.Limits) (old: Bool) (headers: Http.Headers):
    {Throw Http.Refusal} Http.Wire.Framing :=
  match (headers.getAll "content-length", headers.getAll "transfer-encoding") with
    | ([], []) => Length 0
    | ([], [coding]) =>
      Throw.ensure (¬old) (Http.Wire.no 400 "an HTTP/1.0 request has no Transfer-Encoding")
      if coding.toAsciiLower == "chunked" then Chunked
      else Throw.throw (Http.Wire.no 501 "the only Transfer-Encoding read is chunked")
    | ([], _) => Throw.throw (Http.Wire.no 400 "more than one Transfer-Encoding")
    | ([length, ..others], []) =>
      Throw.ensure (others.all (== length)) (Http.Wire.no 400 "two Content-Lengths that differ")
      let count :=
        (length.utf8.toNatDecimal (maxDigits := 19)).orThrow
          (Http.Wire.no 400 "Content-Length is 1 to 19 digits and nothing else")
      Throw.ensure (count ≤ limits.body) (Http.Wire.no 413 "the body is over ${limits.body} bytes")
      Length count
    | _ => Throw.throw (Http.Wire.no 400 "both Content-Length and Transfer-Encoding")

--| A request before its body: the request with no body yet, whether the
--| connection closes after it, and where its body ends.
type Http.Wire.Head = {
  request: Http.Request,
  close: Bool,
  framing: Http.Wire.Framing
}

--| Whether a `Connection` header's value lists `close`.
def Http.Wire.saysClose (value: Text): Bool := (value.split ',').any (.trim.toAsciiLower == "close")

--| The head, from the request line (without its line end) and the header
--| lines (each with its line end).
def Http.Wire.head (limits: Http.Limits) (line block: Bytes): {Throw Http.Refusal} Http.Wire.Head :=
  let (method, target, version) := match line.split " ".utf8 with
    | [method, target, version] => (method, target, version)
    | _ => Throw.throw (Http.Wire.no 400 "the request line is a method, a target and a version, one space between")
  Throw.ensure
    (line.toList.all (byte => 32 ≤ byte.value ∧ byte.value ≠ 127))
    (Http.Wire.no 400 "the request line has a control byte")
  Throw.ensure (¬method.isEmpty ∧ method.toList.all Http.Wire.isToken) (Http.Wire.no 400 "the method isn't a token")
  Throw.ensure (method != "CONNECT".utf8) (Http.Wire.no 501 "CONNECT isn't supported: this is no proxy")
  Throw.ensure
    (¬target.isEmpty ∧ target.toList.all (byte => 33 ≤ byte.value ∧ byte.value ≤ 126 ∧ byte.value ≠ 35))
    (Http.Wire.no 400 "the target is visible ASCII with no fragment")
  let old :=
    if version == "HTTP/1.1".utf8 then False
    else if version == "HTTP/1.0".utf8 then True
    else if version.startsWith "HTTP/".utf8 then Throw.throw (Http.Wire.no 505 "only HTTP/1.1 and HTTP/1.0 are read")
    else Throw.throw (Http.Wire.no 400 "the request line ends with the version")
  let (targetHost, origin) := Http.Wire.originForm target
  let (path, query) := Http.Wire.target origin
  let lines := if block.isEmpty then [] else (block.take (block.length - 2)).split Http.Wire.crlf
  Throw.ensure (lines.length ≤ limits.headerLines) (Http.Wire.no 431 "over ${limits.headerLines} header lines")
  let headers: Http.Headers := { entries = lines.map Http.Wire.header }
  let host := match headers.getAll "host" with
    | [host] => host
    | _ => Throw.throw (Http.Wire.no 400 "exactly one Host header")
  Throw.ensure (Http.Wire.isHost host) (Http.Wire.no 400 "Host is a host name or an address, and perhaps a port")
  match targetHost with
    | Some named =>
      Throw.ensure
        (¬named.isEmpty ∧ named.toAsciiLower == host.toAsciiLower.utf8)
        (Http.Wire.no 400 "the target names a host other than Host's")
    | None => ()
  Throw.ensure
    (Http.Wire.once.all (name => (headers.getAll name).length ≤ 1))
    (Http.Wire.no 400 "a header that may come once comes twice")
  Throw.ensure (headers.get "expect").isNone (Http.Wire.no 417 "Expect isn't supported")
  let framing := Http.Wire.framing limits old headers
  {
    request = { method = Http.Method.parse (method.toText.getOr ""), path, query, headers, body = Bytes.empty },
    close = old ∨ (headers.getAll "connection").any Http.Wire.saysClose,
    framing
  }

-- The body

--| What reading a chunked body gives.
type Http.Wire.Chunks =
  | Wait
  | Whole (body: Bytes) (rest: Bytes)
  | Bad (refusal: Http.Refusal)

--| A chunked body (RFC 9112 §7.1) after the chunks in `pieces` (newest
--| first), with `left` bytes of the body limit unused: each chunk is its
--| size in 1 to 8 hexadecimal digits, a line end, that many bytes and a
--| line end; a chunk of size 0 and one more line end finish it. Chunk
--| extensions and trailers are refused. The chunks are pieces of the
--| input, joined once at the end.
@[tailrec]
def Http.Wire.chunks (left: Nat) (pieces: List Bytes) (bytes: Bytes): Http.Wire.Chunks
    decreasing bytes.length
:=
  match found: (bytes.take 10).find 0 Http.Wire.crlf with
    | None =>
      if bytes.length < 10 then Wait
      else if (bytes.take 9).toList.all Byte.isHexDigit then
        Bad (Http.Wire.no 413 "a chunk is over 8 hexadecimal digits long")
      else Bad (Http.Wire.no 400 "a chunk's size is hexadecimal digits and then a line end")
    | Some at =>
      match (bytes.take at).toNatHex (maxDigits := 8) with
        | None => Bad (Http.Wire.no 400 "a chunk's size is hexadecimal digits and then a line end")
        | Some size =>
          let after := bytes.drop (at + 2)
          if left < size then Bad (Http.Wire.no 413 "the body is over the limit")
          else if size == 0 then
            if after.length < 2 then Wait
            else if after.startsWith Http.Wire.crlf then Whole (Bytes.concat pieces.reverse) (after.drop 2)
            else Bad (Http.Wire.no 400 "the last chunk is followed by a line end: trailers aren't read")
          else if after.length < size + 2 then Wait
          else if (after.drop size).startsWith Http.Wire.crlf then
            Http.Wire.chunks
              (left - size)
              [after.take size, ..pieces]
              (after.drop (size + 2))
              [decreasing := arithmetic [
                Bytes.lengthDrop bytes (at + 2),
                Bytes.lengthDrop (bytes.drop (at + 2)) (size + 2),
                Bytes.findFits (bytes.take 10) 0 Http.Wire.crlf at found,
                Bytes.lengthTakeLe bytes 10,
                Http.Wire.crlfLength
              ]]
          else Bad (Http.Wire.no 400 "a chunk's bytes are followed by a line end")

-- Reading

--| Which refusal a request line over the limit gets: 501 when no space
--| came within the limit, so that it is the method that is too long, and
--| 414 otherwise (RFC 9112 §3).
def Http.Wire.longLine (limits: Http.Limits) (input: Bytes): Http.Refusal :=
  if ((input.take limits.requestLine).find 0 " ".utf8).isSome then
    Http.Wire.no 414 "the request line is over ${limits.requestLine} bytes"
  else Http.Wire.no 501 "the method is over ${limits.requestLine} bytes"

--| The first request in `bytes`, and the bytes after it: `(More, bytes)`
--| while the request isn't all there, `(Complete request close, rest)`
--| once it is, with `rest` untouched for the next call, and `(Refused
--| refusal, bytes)` for one that isn't read (see [`Http.Limits`] and the
--| file's notes for which). One empty line before the request line is
--| skipped.
--|
--| Any answer but `More` depends only on the bytes it was read from: more
--| bytes after them never change it. A head is only looked at once its
--| blank line has arrived, or a limit has passed without one.
def Http.read (bytes: Bytes) (limits: Http.Limits := Http.Limits.default): (Http.Reading, Bytes) :=
  let input := if bytes.startsWith Http.Wire.crlf then bytes.drop 2 else bytes
  match (input.take (limits.requestLine + 1)).find 0 "\n".utf8 with
    | None =>
      if limits.requestLine < input.length then (Refused (Http.Wire.longLine limits input), bytes) else (More, bytes)
    | Some lineEnd =>
      if (input.take lineEnd).endsWith "\r".utf8 then
        let headersFrom := lineEnd + 1
        match (input.take (headersFrom + limits.headers)).find (lineEnd - 1) "\r\n\r\n".utf8 with
          | None =>
            if headersFrom + limits.headers ≤ input.length then
              (Refused (Http.Wire.no 431 "the headers are over ${limits.headers} bytes"), bytes)
            else (More, bytes)
          | Some blank =>
            let read := Throw.toResult (() =>
              Http.Wire.head limits (input.take (lineEnd - 1)) (input.slice headersFrom (blank + 2)))
            let after := input.drop (blank + 4)
            match read with
              | Err refusal => (Refused refusal, bytes)
              | Ok head =>
                match head.framing with
                  | Length count =>
                    if after.length < count then (More, bytes)
                    else (Complete { head.request | body = after.take count } head.close, after.drop count)
                  | Chunked =>
                    match Http.Wire.chunks limits.body [] after with
                      | Wait => (More, bytes)
                      | Whole body rest => (Complete { head.request | body } head.close, rest)
                      | Bad refusal => (Refused refusal, bytes)
      else (Refused (Http.Wire.no 400 "a line ends with a bare line feed"), bytes)

--| Where the reading of one connection has got to: the limits, and the
--| bytes received and not yet read as a request. It performs nothing;
--| whoever owns the connection feeds it what arrives and asks it what it
--| has.
type Http.Reader = { limits: Http.Limits, buffer: Bytes }

--| A reader that has been fed nothing.
def Http.Reader.start (limits: Http.Limits := Http.Limits.default): Http.Reader := { limits, buffer = Bytes.empty }

--| The reader after these bytes arrived.
def Http.Reader.feed (reader: Http.Reader) (bytes: Bytes): Http.Reader :=
  { reader | buffer = reader.buffer.append bytes }

--| What the reader has ([`Http.read`] of what it was fed), and the reader
--| for what comes next: past the request for `Complete`, unchanged for
--| `More`, and unchanged for `Refused`, so that a refused connection stays
--| refused whatever else arrives.
def Http.Reader.next (reader: Http.Reader): (Http.Reading, Http.Reader) :=
  let (reading, rest) := Http.read reader.buffer (limits := reader.limits)
  (reading, { reader | buffer = rest })

--| Feeding in two pieces is feeding their bytes at once: how the bytes
--| arrived, cut anywhere, is nothing the reader can tell.
theorem Http.Reader.feedFeed ∀ (reader: Http.Reader) (a b: Bytes): (reader.feed a).feed b = reader.feed (a.append b) :=
  rewrite Bytes.appendAssoc reader.buffer a b

--| Fed in any number of pieces, the reader is as if fed their bytes joined.
theorem Http.Reader.feedPieces ∀ (reader: Http.Reader) (pieces: List Bytes):
    pieces.foldLeft reader Http.Reader.feed = reader.feed (Bytes.concat pieces) :=
  match pieces with
    | [] => rewrite Bytes.appendEmpty reader.buffer
    | [piece, ..others] =>
      rewrite Http.Reader.feedPieces (reader.feed piece) others then
        Http.Reader.feedFeed reader piece (Bytes.concat others)

-- Writing

--| The words that go with a status code on a response's first line, for
--| the codes a service commonly answers; no words for any other.
def Http.Status.reason (status: Http.Status): Text :=
  [
    (200, "OK"),
    (201, "Created"),
    (202, "Accepted"),
    (204, "No Content"),
    (205, "Reset Content"),
    (301, "Moved Permanently"),
    (302, "Found"),
    (303, "See Other"),
    (304, "Not Modified"),
    (307, "Temporary Redirect"),
    (308, "Permanent Redirect"),
    (400, "Bad Request"),
    (401, "Unauthorized"),
    (403, "Forbidden"),
    (404, "Not Found"),
    (405, "Method Not Allowed"),
    (409, "Conflict"),
    (413, "Content Too Large"),
    (414, "URI Too Long"),
    (415, "Unsupported Media Type"),
    (417, "Expectation Failed"),
    (422, "Unprocessable Content"),
    (429, "Too Many Requests"),
    (431, "Request Header Fields Too Large"),
    (500, "Internal Server Error"),
    (501, "Not Implemented"),
    (502, "Bad Gateway"),
    (503, "Service Unavailable"),
    (504, "Gateway Timeout"),
    (505, "HTTP Version Not Supported")
  ].findMap
    (entry => if entry.fst == status.code then Some entry.snd else None)
    |> .getOr ""

--| Whether a response with this status never has a body: 204 and 304
--| (RFC 9110 §6.4.1).
def Http.Status.bodiless (status: Http.Status): Bool := status.code == 204 ∨ status.code == 304

--| The response as it goes to the client, answering a request made with
--| `method`: the status line, its headers, the body's length, `connection:
--| close` if the connection closes after it, a blank line and the body.
--|
--| The length is counted from the body here, and any header of the
--| response's own that says where a message ends ([`Http.Header.framing`])
--| is left out, so the two can't disagree. A response to `HEAD` gives the
--| length and no body; a 204 or 304 has neither; a 205 has length 0 and no
--| body (RFC 9110 §15.3.6). `method` and `close` have no defaults: a body
--| written after `HEAD` would be read as the next response, so the caller
--| says which request it answers. Since no header holds a
--| line end ([`Http.Header`]), the only blank line before the body is the
--| one written here: text copied into a header can't start a second
--| response.
def Http.Response.toBytes (response: Http.Response) (method: Http.Method) (close: Bool): Bytes :=
  let bodiless := response.status.bodiless
  let reset := response.status.code == 205
  let own :=
    response.headers.entries.filter (header => ¬Http.Header.framing header.name)
      |> .map (header => "${header.name}: ${header.value}\r\n")
  let length := if bodiless then [] else ["content-length: ${if reset then 0 else response.body.length}\r\n"]
  let closing := if close then ["connection: close\r\n"] else []
  let head :=
    Text.concat ["HTTP/1.1 ${response.status.code} ${response.status.reason}\r\n", ..own, ..length, ..closing, "\r\n"]
  if bodiless ∨ reset ∨ method == Http.Method.Head then head.utf8 else Bytes.concat [head.utf8, response.body]

--| A request as the bytes a client would send, for a test of a service
--| through its bytes: the request line with the address percent-encoded
--| ([`Http.Link.text`]), `host: test` unless the request names a host, the
--| request's own headers, the body's length if there is a body, a blank
--| line and the body. A header of the request's own that says where a
--| message ends ([`Http.Header.framing`]) is left out, as a response's is.
--| [`Http.read`] reads the bytes back as the same method, path, query and
--| body, when the path is one a server reads ([`Http.Target.read`]) and
--| the method is a token:
--| `Http.Test.overBytes routes.answer (Http.Test.get "/zones/2").toBytes`.
def Http.Request.toBytes (request: Http.Request): Bytes :=
  let target := Http.Link.text { segments = request.path, query = request.query }
  let host := if (request.headers.get "host").isSome then [] else ["host: test\r\n"]
  let own :=
    request.headers.entries.filter (header => ¬Http.Header.framing header.name)
      |> .map (header => "${header.name}: ${header.value}\r\n")
  let length := if request.body.isEmpty then [] else ["content-length: ${request.body.length}\r\n"]
  let head := Text.concat ["${request.method.name} ${target} HTTP/1.1\r\n", ..host, ..own, ..length, "\r\n"]
  Bytes.concat [head.utf8, request.body]

--| The answers to the requests in `bytes`, as a server would write them
--| on one connection: each request read ([`Http.read`]), answered by
--| `respond` and written ([`Http.Response.toBytes`]), until the bytes run
--| out, a request is refused (its refusal is the last answer) or one asks
--| for the connection to close. Bytes that are only part of a request get
--| no answer. For a test of a service through its bytes:
--| `Http.Test.overBytes (Http.answer routes) "GET /zones/2 HTTP/1.1\r\nHost: a\r\n\r\n".utf8`.
def Http.Test.overBytes (respond: Http.Request → {e} Http.Response)
    (bytes: Bytes) (limits: Http.Limits := Http.Limits.default):
    {e} Bytes :=
  -- Each request read is at least one byte, so `bytes.length` rounds are enough.
  def go (fuel: Nat) (answers: List Bytes) (unread: Bytes): {e} Bytes := match fuel with
    | 0 => Bytes.concat answers.reverse
    | Succ fuel =>
      match Http.read unread (limits := limits) with
        | (More, _) => Bytes.concat answers.reverse
        | (Refused refusal, _) =>
          Bytes.concat [refusal.toResponse.toBytes (method := Http.Method.Get) (close := True), ..answers].reverse
        | (Complete request close, rest) =>
          let answer := (respond request).toBytes (method := request.method) (close := close)
          if close then Bytes.concat [answer, ..answers].reverse else go fuel [answer, ..answers] rest
  go bytes.length [] bytes

-- Tests

--| A reading in a line, for a test to compare.
def Http.Tests.shown: (reading: Http.Reading) → Text
  | More => "more"
  | Refused refusal => "refused ${refusal.status.code}"
  | Complete request close =>
    let headers := request.headers.entries.map (header => "${header.name}=${header.value}") |> .joinWith ";"
    let query := request.query.map (pair => "${pair.fst}=${pair.snd}") |> .joinWith "&"
    "${request.method.name} [${request.path.joinWith ", "}] ?${query} [${headers}] ${request.body.toTextLossy}${if close then " close" else ""}"

--| The reading of `text`'s bytes, and how many bytes are left.
def Http.Tests.read (text: Text): (Text, Nat) :=
  let (reading, rest) := Http.read text.utf8
  (Http.Tests.shown reading, rest.length)

--| The status `text` is refused with, or 0 if it isn't refused.
def Http.Tests.refused (text: Text) (limits: Http.Limits := Http.Limits.default): Nat :=
  match (Http.read text.utf8 (limits := limits)).fst with
    | Refused refusal => refusal.status.code
    | _ => 0

--| Whether cutting `bytes` at `at`, asking the reader between the two
--| pieces, gives what reading them whole gives: the same reading, and the
--| same bytes left.
def Http.Tests.sameCutAt (bytes: Bytes) (at: Nat): Bool :=
  let (whole, wholeRest) := Http.read bytes
  let (early, first) := (Http.Reader.start.feed (bytes.take at)).next
  let second := first.feed (bytes.drop at)
  let (late, last) := second.next
  match early with
    | More => Http.Tests.shown late == Http.Tests.shown whole ∧ last.buffer == wholeRest
    | _ => Http.Tests.shown early == Http.Tests.shown whole ∧ second.buffer == wholeRest

--| [`Http.Tests.sameCutAt`] at every place `text`'s bytes can be cut.
def Http.Tests.sameHoweverCut (text: Text): Bool :=
  (List.range 0 (text.utf8.length + 1)).all (Http.Tests.sameCutAt text.utf8)

def Http.Tests.curlGet: Text :=
  "GET /parcels/0?fields=grams HTTP/1.1\r\nHost: 127.0.0.1:50848\r\nUser-Agent: curl/8.14.1\r\nAccept: */*\r\n\r\n"

def Http.Tests.curlPost: Text :=
  "POST /quotes HTTP/1.1\r\nHost: a\r\nContent-Type: application/json\r\nContent-Length: 35\r\n\r\n{\"postcode\":\"EH1 1AA\",\"grams\":1200}"

def Http.Tests.curlChunked: Text :=
  "POST /quotes HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked\r\n\r\n11\r\n{\"postcode\":\"EH1 \r\n12\r\n1AA\",\"grams\":1200}\r\n0\r\n\r\n"

test "Http.read: what curl sends for a GET" :=
  Http.Tests.read Http.Tests.curlGet
    == ("GET [parcels, 0] ?fields=grams [host=127.0.0.1:50848;user-agent=curl/8.14.1;accept=*/*] ", 0)
test "Http.read: a POST by length, and the same body chunked" :=
  Http.Tests.read Http.Tests.curlPost
    == (
      "POST [quotes] ? [host=a;content-type=application/json;content-length=35] {\"postcode\":\"EH1 1AA\",\"grams\":1200}",
      0
    )
    ∧ Http.Tests.read Http.Tests.curlChunked
      == ("POST [quotes] ? [host=a;transfer-encoding=chunked] {\"postcode\":\"EH1 1AA\",\"grams\":1200}", 0)
test "Http.read: part of a request asks for more" :=
  [0, 1, 20, 60, 100, Http.Tests.curlPost.utf8.length - 1].all (count =>
    (Http.read (Http.Tests.curlPost.utf8.take count)).fst |> Http.Tests.shown |> (== "more"))
test "Http.read: two requests in one buffer are read one at a time" :=
  let (first, rest) := Http.read (Http.Tests.curlPost ++ Http.Tests.curlGet ++ "GET /").utf8
  let (second, last) := Http.read rest
  (
    Http.Tests.shown first,
    rest == Http.Tests.curlGet.utf8.append "GET /".utf8,
    (Http.Tests.read Http.Tests.curlGet).fst
  )
    == ((Http.Tests.read Http.Tests.curlPost).fst, True, Http.Tests.shown second)
    ∧ last == "GET /".utf8
    ∧ Http.Tests.shown (Http.read last).fst == "more"
test "Http.read: one empty line before a request is skipped, a second isn't" :=
  (Http.Tests.read ("\r\n" ++ Http.Tests.curlGet)).fst == (Http.Tests.read Http.Tests.curlGet).fst
    ∧ Http.Tests.refused ("\r\n\r\n" ++ Http.Tests.curlGet) == 400
test "Http.read: HTTP/1.0 and Connection: close end the connection" :=
  [
    Http.Tests.read "GET / HTTP/1.0\r\nHost: a\r\n\r\n",
    Http.Tests.read "GET / HTTP/1.1\r\nHost: a\r\nConnection: Keep-Alive, Close\r\n\r\n"
  ]
    == [("GET [] ? [host=a]  close", 0), ("GET [] ? [host=a;connection=Keep-Alive, Close]  close", 0)]

-- docs/proposals/http.md §2.3, row by row.
test "Http.read: a length and an encoding, or lengths that disagree or aren't numbers, are 400" :=
  ["POST / HTTP/1.1\r\nHost: a\r\nContent-Length: 3\r\nTransfer-Encoding: chunked\r\n\r\n0\r\n\r\n",
        "POST / HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked\r\nContent-Length: 3\r\n\r\nabc",
        "POST / HTTP/1.1\r\nHost: a\r\nContent-Length: 3\r\nContent-Length: 4\r\n\r\nabcd",
        "POST / HTTP/1.1\r\nHost: a\r\nContent-Length: 3\r\nContent-Length: 03\r\n\r\nabc",
        "POST / HTTP/1.1\r\nHost: a\r\nContent-Length: 3, 3\r\n\r\nabc",
        "POST / HTTP/1.1\r\nHost: a\r\nContent-Length: +3\r\n\r\nabc",
        "POST / HTTP/1.1\r\nHost: a\r\nContent-Length: 0x3\r\n\r\nabc",
        "POST / HTTP/1.1\r\nHost: a\r\nContent-Length: -1\r\n\r\n",
        "POST / HTTP/1.1\r\nHost: a\r\nContent-Length:\r\n\r\n",
        "POST / HTTP/1.1\r\nHost: a\r\nContent-Length: 99999999999999999999\r\n\r\n",
        "POST / HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked\r\nTransfer-Encoding: chunked\r\n\r\n0\r\n\r\n",
        "POST / HTTP/1.0\r\nHost: a\r\nTransfer-Encoding: chunked\r\n\r\n0\r\n\r\n"].map Http.Tests.refused
    == List.replicate 12 400
test "Http.read: two lengths that agree are one" :=
  Http.Tests.read "POST / HTTP/1.1\r\nHost: a\r\nContent-Length: 3\r\nContent-Length: 3\r\n\r\nabcd"
    == ("POST [] ? [host=a;content-length=3;content-length=3] abc", 1)
test "Http.read: an encoding other than exactly chunked is 501" :=
  ["POST / HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: gzip, chunked\r\n\r\n",
        "POST / HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: identity\r\n\r\n",
        "POST / HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked, chunked\r\n\r\n"].map Http.Tests.refused
    == [501, 501, 501]
    ∧ (Http.Tests.read "POST / HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: Chunked\r\n\r\n0\r\n\r\n").snd == 0
test "Http.read: a bare line feed or carriage return, a folded header, a blank before a colon or a header are 400" :=
  ["GET / HTTP/1.1\nHost: a\r\n\r\n", "GET / HTTP/1.1\nHost: a\n\n", "GET / HTTP/1.1\r\nHost: a\nX: b\r\n\r\n",
        "GET / HTTP/1.1\r\nHost: a\r\nX: b\rc\r\n\r\n", "GET / HTTP/1.1\r\nHost: a\r\nX: b\r\n c\r\n\r\n",
        "GET / HTTP/1.1\r\nHost: a\r\nX: b\r\n\tc\r\n\r\n", "GET / HTTP/1.1\r\nHost : a\r\n\r\n",
        "GET / HTTP/1.1\r\n Host: a\r\n\r\n", "GET / HTTP/1.1\r\nHost: a\r\nX: b\u{0}c\r\n\r\n",
        "GET / HTTP/1.1\r\nHost: a\r\nX: b\u{7}c\r\n\r\n", "GET / HTTP/1.1\r\nHost: a\r\nno colon\r\n\r\n",
        "GET  / HTTP/1.1\r\nHost: a\r\n\r\n", "GET / HTTP/1.1 \r\nHost: a\r\n\r\n",
        "GET /a b HTTP/1.1\r\nHost: a\r\n\r\n", "G(T / HTTP/1.1\r\nHost: a\r\n\r\n",
        "GET / http/1.1\r\nHost: a\r\n\r\n"].map Http.Tests.refused
    == List.replicate 16 400
test "Http.read: no Host, or two, is 400" :=
  ["GET / HTTP/1.1\r\n\r\n", "GET / HTTP/1.1\r\nAccept: */*\r\n\r\n", "GET / HTTP/1.1\r\nHost: a\r\nHost: a\r\n\r\n",
        "GET / HTTP/1.1\r\nHost: a\r\nhost: b\r\n\r\n"].map Http.Tests.refused
    == [400, 400, 400, 400]
test "Http.read: bad chunks" :=
  ["5\r\nabcde\r\n0\r\n\r\n", "123456789\r\n", "ffffffff\r\n", "100001\r\n", "\r\nabc\r\n0\r\n\r\n",
    "5;name=value\r\nabcde\r\n0\r\n\r\n", "5 \r\nabcde\r\n0\r\n\r\n", "0x5\r\nabcde\r\n0\r\n\r\n",
    "-5\r\nabcde\r\n0\r\n\r\n", "5\nabcde\r\n0\r\n\r\n", "5\r\nabcdef\r\n0\r\n\r\n", "5\r\nabcde\n0\r\n\r\n",
    "5\r\nabcde\r\n0\r\nTrailer: x\r\n\r\n", "zzzzzzzzzzzz"].map
    (body => Http.Tests.refused ("POST / HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked\r\n\r\n" ++ body))
    == [0, 413, 413, 413, 400, 400, 400, 400, 400, 400, 400, 400, 400, 400]
test "Http.read: the limits, each with its status" :=
  let small: Http.Limits := { requestLine = 40, headers = 60, headerLines = 3, body = 10 }
  [
    Http.Tests.refused "GET /${Text.repeat "a" 40} HTTP/1.1\r\nHost: a\r\n\r\n" (limits := small),
    Http.Tests.refused "GET /${Text.repeat "a" 40}" (limits := small),
    Http.Tests.refused (Text.repeat "A" 41) (limits := small),
    Http.Tests.refused "GET / HTTP/1.1\r\nHost: a\r\nX: ${Text.repeat "a" 60}\r\n\r\n" (limits := small),
    Http.Tests.refused "GET / HTTP/1.1\r\nHost: a\r\nX: ${Text.repeat "a" 60}" (limits := small),
    Http.Tests.refused "GET / HTTP/1.1\r\nHost: a\r\nA: 1\r\nB: 2\r\nC: 3\r\n\r\n" (limits := small),
    Http.Tests.refused "POST / HTTP/1.1\r\nHost: a\r\nContent-Length: 11\r\n\r\n" (limits := small),
    Http.Tests.refused "POST / HTTP/1.1\r\nHost: a\r\nContent-Length: 10\r\n\r\n0123456789" (limits := small),
    Http.Tests.refused "GET / HTTP/1.1\r\nHost: a\r\nA: 1\r\nB: 2\r\n\r\n" (limits := small),
    Http.Tests.refused "POST / HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked\r\n\r\n8\r\n01234567\r\n3\r\n"
      (limits := small),
    Http.Tests.refused "POST / HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked\r\n\r\n8\r\n01234567\r\n2\r\n89\r\n0\r\n\r\n"
      (limits := small),
    Http.Tests.refused "GET / HTTP/2.0\r\nHost: a\r\n\r\n",
    Http.Tests.refused "POST / HTTP/1.1\r\nHost: a\r\nExpect: 100-continue\r\nContent-Length: 3\r\n\r\n"
  ]
    == [414, 414, 501, 431, 431, 431, 413, 0, 0, 413, 0, 505, 417]
test "Http.read: the path is cut first and decoded second" :=
  ["/a%2Fb/c", "/a/.../b/.c", "/caf%C3%A9/%E2%82%AC", "/a/b/", "/",
    "/search?q=a%20b&lang=en&flag&x=1=2&plus=a+b&%3D=%26", "http://a/a/b?c=d", "HTTPS://A", "/a%252Fb", "http://a?x=1",
    "https://a?next=/a/b", "http://a?/admin"].map
    (target => (Http.Tests.read "GET ${target} HTTP/1.1\r\nHost: a\r\n\r\n").fst)
    == ["GET [a/b, c] ? [host=a] ", "GET [a, ..., b, .c] ? [host=a] ", "GET [café, €] ? [host=a] ",
      "GET [a, b, ] ? [host=a] ", "GET [] ? [host=a] ",
      "GET [search] ?q=a b&lang=en&flag=&x=1=2&plus=a+b&==& [host=a] ", "GET [a, b] ?c=d [host=a] ",
      "GET [] ? [host=a] ", "GET [a%2Fb] ? [host=a] ", "GET [] ?x=1 [host=a] ", "GET [] ?next=/a/b [host=a] ",
      "GET [] ?/admin= [host=a] "]
test "Http.read: a path has one spelling: an empty, . or .. segment, or an escape that isn't needed, is 400" :=
  ["//admin", "/admin//", "/a//b", "//", "/a/./b", "/a/../b", "/.", "/..", "/a/..", "/%61dmin", "/a%2Eb", "/%7Euser",
    "/a%2D%5f", "/%2E%2E/a", "http://a//admin"].map
    (target => Http.Tests.refused "GET ${target} HTTP/1.1\r\nHost: a\r\n\r\n")
    == List.replicate 15 400
    ∧ ["/admin/", "/a%20b", "/?a=%61&b=..&&c=//"].map (target =>
      (Http.Tests.read "GET ${target} HTTP/1.1\r\nHost: a\r\n\r\n").fst)
      == ["GET [admin, ] ? [host=a] ", "GET [a b] ? [host=a] ", "GET [] ?a=a&b=..&c=// [host=a] "]
test "Http.read: a target with a NUL, a control byte, bad UTF-8, a bad escape or no slash is 400" :=
  ["/a%00b", "/a%0Ab", "/a%7Fb", "/%FF", "/%C3", "/a%2", "/a%zz", "/a?b=%", "*", "example.com:443", "/a#b",
    "/caf\u{e9}"].map
    (target => Http.Tests.refused "GET ${target} HTTP/1.1\r\nHost: a\r\n\r\n")
    == List.replicate 12 400
test "Http.Reader: cut anywhere, with the reader asked in between, a request reads the same" :=
  ["GET /parcels/0?fields=grams HTTP/1.1\r\nHost: a\r\nAccept: */*\r\n\r\n",
        "POST /q HTTP/1.1\r\nHost: a\r\nContent-Length: 5\r\n\r\nabcdeGET / HTTP/1.1\r\nHost: a\r\n\r\n",
        "POST /q HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked\r\n\r\n3\r\nabc\r\nA\r\n0123456789\r\n0\r\n\r\nGET",
        "\r\nGET /a%2Fb HTTP/1.0\r\nHost: a\r\n\r\nGET",
        "POST / HTTP/1.1\r\nHost: a\r\nContent-Length: 3\r\nContent-Length: 4\r\n\r\nabcd",
        "GET / HTTP/1.1\nHost: a\r\n\r\n",
        "POST / HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked\r\n\r\n1\r\na\r\n123456789\r\n"].all
      Http.Tests.sameHoweverCut
test "Http.Reader: a refused connection stays refused" :=
  let reader := Http.Reader.start.feed "GET / HTTP/1.1\r\nHost : a\r\n\r\n".utf8
  let (first, after) := reader.next
  let (second, _) := (after.feed Http.Tests.curlGet.utf8).next
  (Http.Tests.shown first, Http.Tests.shown second) == ("refused 400", "refused 400")

--| The length a written response declares and the bytes after its head's
--| blank line, with how many blank lines the head has before them.
def Http.Tests.written (bytes: Bytes): (Option Nat, Nat, Nat) :=
  let head := (bytes.find 0 "\r\n\r\n".utf8).getOr bytes.length
  let lines := (bytes.take head).split Http.Wire.crlf
  let declared := lines.findMap (line =>
    if line.startsWith "content-length: ".utf8 then (line.drop 16).toNatDecimal (maxDigits := 19) else None)
  (declared, bytes.length - (head + 4), lines.length)

--| 200, with `text` as a JSON string.
def Http.Tests.says (text: Text): Http.Response := Http.Response.ofJson Http.Status.ok (Json.JText text)

test "Http.Response.toBytes: the bytes of a small answer" :=
  ((Http.Tests.says "hi").withHeader "cache-control" "no-store").toBytes (method := Http.Method.Get) (close := False)
    |> .toText
    == Some
        "HTTP/1.1 200 OK\r\ncontent-type: application/json\r\ncache-control: no-store\r\ncontent-length: 4\r\n\r\n\"hi\""
test "Http.Response.toBytes: HEAD has the length and no body; 204 has neither; close is said" :=
  [
    (Http.Tests.says "abc").toBytes (method := Http.Method.Head) (close := True),
    Http.noContent.toBytes (method := Http.Method.Get) (close := False),
    ({ status = Http.Status.noContent, headers = Http.Headers.empty, body = "abc".utf8 }: Http.Response).toBytes
      (method := Http.Method.Get)
      (close := False),
    (Http.Response.empty (Http.Status.of 299)).toBytes (method := Http.Method.Get) (close := False)
  ].map
    (.toText)
    == [
      Some "HTTP/1.1 200 OK\r\ncontent-type: application/json\r\ncontent-length: 5\r\nconnection: close\r\n\r\n",
      Some "HTTP/1.1 204 No Content\r\n\r\n",
      Some "HTTP/1.1 204 No Content\r\n\r\n",
      Some "HTTP/1.1 299 \r\ncontent-length: 0\r\n\r\n"
    ]
test "Http.Response.toBytes: the length written is the body's, whatever the response's own headers say" :=
  let lying :=
    (Http.Header.parse "Content-Length" "1").toList ++ (Http.Header.parse "transfer-encoding" "chunked").toList
  [0, 1, 9, 10, 99, 100, 12345].all (count =>
    let response: Http.Response :=
      { status = Http.Status.ok, headers = { entries = lying }, body = (Text.repeat "é" count).utf8 }
    Http.Tests.written (response.toBytes (method := Http.Method.Get) (close := False))
      == (Some (2 * count), 2 * count, 2))
test "Http.Request.toBytes: the bytes of a request, and the reader reads them back" :=
  let ask := (Http.Test.postText "/caf%C3%A9/a%2Fb/?q=a%20b&flag&x=1=2" "{\"grams\":40}").withHeader "x-user" "ada"
  let plain := Http.Test.get "/"
  let readBack := (request: Http.Request) =>
    match Http.read request.toBytes with
      | (Complete read close, rest) =>
        read.method == request.method
          ∧ read.path == request.path
          ∧ read.query == request.query
          ∧ read.body == request.body
          ∧ read.headers.get "x-user" == request.headers.get "x-user"
          ∧ ¬close
          ∧ rest.isEmpty
      | _ => False
  ask.toBytes.toText
    == Some
        "POST /caf%C3%A9/a%2Fb/?q=a%20b&flag=&x=1%3D2 HTTP/1.1\r\nhost: test\r\nx-user: ada\r\ncontent-length: 12\r\n\r\n{\"grams\":40}"
    ∧ plain.toBytes.toText == Some "GET / HTTP/1.1\r\nhost: test\r\n\r\n"
    ∧ ((plain.withHeader "host" "zones.example").toBytes.toText) == Some "GET / HTTP/1.1\r\nhost: zones.example\r\n\r\n"
    ∧ [ask, plain, Http.Test.get "/zones/2", Http.Test.request Http.Method.Delete "/zones/2/" Bytes.empty].all readBack
test "Http.Test.overBytes: requests in, answers out, and a refusal is the last" :=
  let respond := (request: Http.Request) =>
    Http.Response.ofJson Http.Status.ok (Json.JText "${request.method.name} [${request.path.joinWith ", "}]")
  (Http.Test.overBytes respond
    ("GET /a HTTP/1.1\r\nHost: a\r\n\r\nHEAD /b HTTP/1.1\r\nHost: a\r\n\r\nGET /c HTTP/1.1\r\n\r\nGET /d HTTP/1.1\r\nHost: a\r\n\r\n").utf8).toText
    == Some
      ("HTTP/1.1 200 OK\r\ncontent-type: application/json\r\ncontent-length: 9\r\n\r\n\"GET [a]\""
        ++ "HTTP/1.1 200 OK\r\ncontent-type: application/json\r\ncontent-length: 10\r\n\r\n"
        ++ "HTTP/1.1 400 Bad Request\r\ncontent-type: application/json\r\ncontent-length: 65\r\nconnection: close\r\n\r\n{\"code\":\"unreadable_request\",\"message\":\"exactly one Host header\"}")

--| The status a GET of `/` with these header lines after `Host: a` is
--| refused with, or 0.
def Http.Tests.refusedWith (lines: List Text): Nat :=
  Http.Tests.refused "GET / HTTP/1.1\r\nHost: a\r\n${Text.concat (lines.map (line => line ++ "\r\n"))}\r\n"

--| The status a GET of `target` with this `Host` is refused with, or 0.
def Http.Tests.refusedAt (target host: Text): Nat :=
  Http.Tests.refused "GET ${target} HTTP/1.1\r\nHost: ${host}\r\n\r\n"

test "Http.read: an absolute-form target's host is Host's, or the request is refused" :=
  [("http://a/admin", "a"), ("http://EXAMPLE.com:8080/x", "example.COM:8080"), ("https://[::1]:80/x", "[::1]:80")].map
    (pair => Http.Tests.refusedAt pair.fst pair.snd)
    == [0, 0, 0]
    ∧ [
      ("http://other.example/admin", "public.example"),
      ("http://a@b/c", "b"),
      ("http://a\\b/c", "a"),
      ("http:///admin", "a"),
      ("http://a:80/x", "a"),
      ("http://a/x", "a:80")
    ].map
      (pair => Http.Tests.refusedAt pair.fst pair.snd)
      == List.replicate 6 400
test "Http.read: Host is a host name or an address and a port, nothing else" :=
  ["example.com", "example.com:8080", "127.0.0.1", "[::1]:80", "[2001:db8::1]", "a%41b", "a:"].map (host =>
    Http.Tests.refusedAt "/" host)
    == List.replicate 7 0
    ∧ ["a/../b @c", "a, b", "a b", "a/b", "a@b", "a:b", "a:80:80", "[::1", "[zz]", "[::1]x", "a?b", "a#b", "a%4",
      "caf\u{e9}"].map
      (host => Http.Tests.refusedAt "/" host)
      == List.replicate 14 400
test "Http.read: CONNECT is 501, and a bare carriage return in the request line is 400" :=
  [
    Http.Tests.refused "CONNECT /x HTTP/1.1\r\nHost: a\r\n\r\n",
    Http.Tests.refused "CONNECT a:443 HTTP/1.1\r\nHost: a:443\r\n\r\n",
    Http.Tests.refused "GET / HTTP/1.1\rX\r\nHost: a\r\n\r\n",
    Http.Tests.refused "GET / HTTP/9\rX\r\nHost: a\r\n\r\n"
  ]
    == [501, 501, 400, 400]
test "Http.read: C1 controls and the line and paragraph separators are refused, decoded in a target or in a header" :=
  ["/a%C2%85b", "/a%C2%80", "/%C2%9F", "/a%E2%80%A8b", "/a%E2%80%A9", "/a?x=%C2%85", "/a?%E2%80%A8=1"].map (target =>
    Http.Tests.refusedAt target "a")
    == List.replicate 7 400
    ∧ ["X: a\u{85}b", "X: \u{80}", "X: a\u{9f}", "X: a\u{2028}b", "X: a\u{2029}"].map (line =>
      Http.Tests.refusedWith [line])
      == List.replicate 5 400
    ∧ [
      Http.Tests.refusedAt "/caf%C3%A9/%C2%A0/%E2%80%A7" "a",
      Http.Tests.refusedWith ["X: caf\u{e9}\u{a0}\u{2027}\u{202a}"]
    ]
      == [0, 0]
test "Http.read: a header named as a framing header with _ for - is refused" :=
  ["Content_Length: 0", "content_length: 0", "Transfer_Encoding: chunked", "transfer_encoding: identity"].map (line =>
    Http.Tests.refusedWith [line])
    == List.replicate 4 400
    ∧ Http.Tests.refusedWith ["X_Content: 0", "content_type: a/b"] == 0
test "Http.read: a header that may come once is refused twice; a list header may repeat" :=
  [
        ["Authorization: Bearer one", "authorization: Bearer two"],
        ["Content-Type: application/json", "Content-Type: application/json"],
        ["Cookie: a=1", "Cookie: b=2"],
        ["Proxy-Authorization: Basic eA==", "Proxy-Authorization: Basic eA=="],
        ["User-Agent: a", "User-Agent: b"],
        ["Referer: /a", "Referer: /b"],
        ["Range: bytes=0-1", "Range: bytes=2-3"],
        ["If-Modified-Since: x", "If-Modified-Since: y"],
        ["Date: x", "Date: y"],
        ["From: a@b", "From: c@d"],
        ["Max-Forwards: 1", "Max-Forwards: 2"]
      ].map Http.Tests.refusedWith
    == List.replicate 11 400
    ∧ [
          ["Accept: text/html", "Accept: application/json"],
          ["Cache-Control: no-cache", "Cache-Control: no-store"],
          ["X-Forwarded-For: 1.2.3.4", "X-Forwarded-For: 5.6.7.8"],
          ["If-None-Match: \"a\"", "If-None-Match: \"b\""],
          ["Authorization: Bearer one", "Cookie: a=1; b=2", "Content-Type: a/b"]
        ].map Http.Tests.refusedWith
      == List.replicate 5 0
test "Http.Response.toBytes: a 205 has length 0 and no body" :=
  (({ status = Http.Status.of 205, headers = Http.Headers.empty, body = "abc".utf8 }: Http.Response).toBytes
    (method := Http.Method.Get)
    (close := False)).toText
    == Some "HTTP/1.1 205 Reset Content\r\ncontent-length: 0\r\n\r\n"
test "Http.Header: a name is a token" :=
  ["x(y)", "x y", "x\"y", "x/y", "x@y", "x[y]", "x{y}", "x,y", "x;y", "x=y", "x<y", "x?y", "x\\y"].map (name =>
    (Http.Header.parse name "1").isSome)
    == List.replicate 13 False
    ∧ ((Http.Header.parse "X-y_z.1~!#$%&'*+^`|" "1").map (.name)) == Some "x-y_z.1~!#$%&'*+^`|"
