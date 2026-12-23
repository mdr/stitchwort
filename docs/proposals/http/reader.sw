-- An HTTP/1.1 request reader written by hand over `List Nat` (a byte each),
-- the same head read with std's `Parse`, and a small JSON reader, with a
-- `main` that runs one of them many times so the cost per byte can be
-- counted (docs/proposals/http.md, §8). An experiment: the real one reads
-- `Bytes`.
namespace HttpReader

import Std (IO, List, Nat, Option, Parse, Text)

type Head = {
  method: List Nat,
  target: List Nat,
  headers: List (List Nat, List Nat)
}

type Request = { head: Head, body: List Nat }

--| What reading gives: a value and the bytes after it, a request for more
--| bytes, or a refusal with the status to answer.
type Read (a: Type) =
  | Done (value: a) (rest: List Nat)
  | More
  | Bad (status: Nat) (why: Text)

type Limits = { head: Nat, headers: Nat, body: Nat }

--| RFC 9110 §5.6.2's `tchar`: what a method or a header name is made of.
def isTokenByte (b: Nat): Bool :=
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

def lower (b: Nat): Nat := if 65 ≤ b ∧ b ≤ 90 then b + 32 else b

type Scan = | Found (length: Nat) | Short | TooLong

def Scan.shown: Scan → Text
  | Found length => "found ${length}"
  | Short => "short"
  | TooLong => "too long"

--| Where the head ends (after its blank line), looking at no more than
--| `limit + 4` bytes.
@[tailrec]
def headEnd (seen limit: Nat) (bytes: List Nat): Scan := match bytes with
  | [13, 10, 13, 10, .._] => Found (seen + 4)
  | [_, ..rest] => if limit ≤ seen then TooLong else headEnd (seen + 1) limit rest
  | [] => Short

--| The token at the front and what follows it. A header's name is read
--| with `fold`, in lower case; a method is case-sensitive and is not.
@[tailrec]
def token (fold: Bool) (acc bytes: List Nat): (List Nat, List Nat) := match bytes with
  | [b, ..rest] => if isTokenByte b then token fold [if fold then lower b else b, ..acc] rest else (acc.reverse, bytes)
  | [] => (acc.reverse, [])

@[tailrec]
def target (acc bytes: List Nat): (List Nat, List Nat) := match bytes with
  | [b, ..rest] => if 32 < b ∧ b ≠ 127 then target [b, ..acc] rest else (acc.reverse, bytes)
  | [] => (acc.reverse, [])

def isBlank (b: Nat): Bool := b == 32 ∨ b == 9

--| A field's value up to its CRLF, without the blanks round it. A bare CR
--| or LF, or another control byte, is no value (RFC 9112 §2.2, §5.5).
@[tailrec]
def fieldValue (acc bytes: List Nat): Option (List Nat, List Nat) := match bytes with
  | [13, 10, ..rest] => Some ((acc.dropWhile isBlank).reverse, rest)
  | [b, ..rest] => if b == 9 ∨ (32 ≤ b ∧ b ≠ 127) then fieldValue [b, ..acc] rest else None
  | [] => None

--| The header lines up to the blank one. A line that starts with a blank
--| (obsolete folding), or has a blank before its colon, has no name where
--| one is needed, and is refused (RFC 9112 §5.1, §5.2).
def fields (fuel: Nat) (acc: List (List Nat, List Nat)) (bytes: List Nat): Read (List (List Nat, List Nat)) :=
  match bytes with
    | [13, 10, ..rest] => Done acc.reverse rest
    | _ =>
      match fuel with
        | 0 => Bad 431 "too many header lines"
        | Succ fuel =>
          match token True [] bytes with
            | ([], _) => Bad 400 "a header line needs a name"
            | (name, [58, ..rest]) =>
              match fieldValue [] (rest.dropWhile isBlank) with
                | Some (value, rest) => fields fuel [(name, value), ..acc] rest
                | None => Bad 400 "a header's value has a control byte or a bare line end"
            | _ => Bad 400 "a header's name is followed at once by a colon"

def readHead (limits: Limits) (bytes: List Nat): Read Head := match headEnd 0 limits.head bytes with
  | Short => More
  | TooLong => Bad 431 "the request's head is too long"
  | Found _ =>
    match token False [] bytes with
      | ([], _) => Bad 400 "no method"
      | (method, [32, ..rest]) =>
        match target [] rest with
          | ([], _) => Bad 400 "no target"
          | (target, [32, 72, 84, 84, 80, 47, 49, 46, 49, 13, 10, ..rest]) =>
            match fields limits.headers [] rest with
              | Done headers rest => Done { method, target, headers } rest
              | More => More
              | Bad status why => Bad status why
          | _ => Bad 400 "expected ' HTTP/1.1' and a line end"
      | _ => Bad 400 "expected a space after the method"

def contentLength: List Nat := [99, 111, 110, 116, 101, 110, 116, 45, 108, 101, 110, 103, 116, 104]

def transferEncoding: List Nat := [116, 114, 97, 110, 115, 102, 101, 114, 45, 101, 110, 99, 111, 100, 105, 110, 103]

def chunked: List Nat := [99, 104, 117, 110, 107, 101, 100]

@[tailrec]
def decimal (value: Nat) (bytes: List Nat): Option Nat := match bytes with
  | [b, ..rest] => if 48 ≤ b ∧ b ≤ 57 then decimal (value * 10 + (b - 48)) rest else None
  | [] => Some value

type Framing =
  | Length (bytes: Nat)
  | Chunked
  | BadFraming (status: Nat) (why: Text)

--| How long the body is. Both a length and an encoding, or two lengths that
--| differ, is how one proxy and one server come to disagree about where a
--| request ends, so both are refused (RFC 9112 §6.3).
def framing (headers: List (List Nat, List Nat)): Framing :=
  let lengths := headers.filter (header => header.fst == contentLength) |> .map (.snd)
  let encodings := headers.filter (header => header.fst == transferEncoding) |> .map (.snd)
  match (lengths, encodings) with
    | ([], []) => Length 0
    | ([], [encoding]) => if encoding.map lower == chunked then Chunked else BadFraming 501 "only chunked is read"
    | ([], _) => BadFraming 400 "more than one Transfer-Encoding"
    | ([length, ..others], []) =>
      if others.all (== length) then
        match length with
          | [] => BadFraming 400 "an empty Content-Length"
          | digits =>
            match decimal 0 digits with
              | Some n => Length n
              | None => BadFraming 400 "Content-Length isn't a number"
      else BadFraming 400 "two Content-Lengths that differ"
    | _ => BadFraming 400 "both Content-Length and Transfer-Encoding"

--| The first `count` bytes and the rest, or `None` when there are fewer.
@[tailrec]
def takeExact (count: Nat) (acc bytes: List Nat): Option (List Nat, List Nat) := match count with
  | 0 => Some (acc.reverse, bytes)
  | Succ less =>
    match bytes with
      | [b, ..rest] => takeExact less [b, ..acc] rest
      | [] => None

def hexValue (b: Nat): Option Nat :=
  if 48 ≤ b ∧ b ≤ 57 then Some (b - 48)
  else if 97 ≤ b ∧ b ≤ 102 then Some (b - 87)
  else if 65 ≤ b ∧ b ≤ 70 then Some (b - 55)
  else None

@[tailrec]
def hex (value digits: Nat) (bytes: List Nat): (Nat, Nat, List Nat) := match bytes with
  | [b, ..rest] =>
    match hexValue b with
      | Some digit => hex (value * 16 + digit) (digits + 1) rest
      | None => (value, digits, bytes)
  | [] => (value, digits, [])

--| A chunked body: sizes in hex, each chunk followed by CRLF, a zero chunk
--| and a blank line to end. Chunk extensions and trailers are refused here.
def chunks (fuel left: Nat) (acc bytes: List Nat): Read (List Nat) := match fuel with
  | 0 => Bad 400 "too many chunks"
  | Succ fuel =>
    match hex 0 0 bytes with
      | (_, _, []) => More
      | (_, 0, _) => Bad 400 "a chunk needs a size"
      | (0, _, [13, 10, 13, 10, ..rest]) => Done acc.reverse rest
      | (0, _, [13, 10, 13]) => More
      | (0, _, [13, 10]) => More
      | (0, _, [13]) => More
      | (size, digits, [13, 10, ..rest]) =>
        if 8 < digits ∨ left < size then Bad 413 "the body is too long"
        else
          match takeExact size acc rest with
            | Some (taken, [13, 10, ..rest]) => chunks fuel (left - size) taken.reverse rest
            | Some (_, [13]) => More
            | Some (_, []) => More
            | Some _ => Bad 400 "a chunk is followed by a line end"
            | None => More
      | (_, _, [13]) => More
      | _ => Bad 400 "a chunk's size is followed by a line end"

def readRequest (limits: Limits) (bytes: List Nat): Read Request := match readHead limits bytes with
  | More => More
  | Bad status why => Bad status why
  | Done head rest =>
    match framing head.headers with
      | BadFraming status why => Bad status why
      | Chunked =>
        match chunks (limits.body + 1) limits.body [] rest with
          | Done body rest => Done { head, body } rest
          | More => More
          | Bad status why => Bad status why
      | Length n =>
        if limits.body < n then Bad 413 "the body is too long"
        else
          match takeExact n [] rest with
            | Some (body, rest) => Done { head, body } rest
            | None => More

-- Printing, for the read-back tests

def crlf: List Nat := [13, 10]

def Request.print (request: Request): List Nat :=
  request.head.method
    ++ [32]
    ++ request.head.target
    ++ [32, 72, 84, 84, 80, 47, 49, 46, 49, 13, 10]
    ++ (request.head.headers.map (header => header.fst ++ [58, 32] ++ header.snd ++ crlf) |> .concat)
    ++ crlf
    ++ request.body

-- The two statements of docs/proposals/http.md §2.5, type-checked here and
-- not proved.

--| Where the head ends depends only on the first `limit + 4` bytes: the
--| reader can't be made to scan an endless head.
def NeverPastTheLimit: Prop :=
  ∀ (limit: Nat) (bytes: List Nat) => headEnd 0 limit bytes = headEnd 0 limit (bytes.take (limit + 4))

--| A request we would print, read back from the front of any bytes, is that
--| request, with the bytes after it untouched. `printable` says which
--| requests those are (§2.5 lists its clauses).
def ReadsBack (printable: Limits → Request → Prop): Prop :=
  ∀ (limits: Limits) (request: Request) (after: List Nat) => printable limits request
    → readRequest limits (request.print ++ after) = Done request after

-- The same head with std's `Parse`

def byte (expected: Nat): {Parse Nat} () :=
  let _ := Parse.satisfy "a byte" (== expected)
  ()

def headerP(): {Parse Nat} (List Nat, List Nat) :=
  let name := Parse.span1 "a header's name" isTokenByte
  byte 58
  let _ := Parse.span isBlank
  let value := Parse.span (b => b == 9 ∨ (32 ≤ b ∧ b ≠ 127))
  byte 13
  byte 10
  (name.toList.map lower, (value.reverse.dropWhile isBlank).reverse)

def headP(): {Parse Nat} Head :=
  let method := Parse.span1 "a method" isTokenByte
  byte 32
  let target := Parse.span1 "a target" (b => 32 < b ∧ b ≠ 127)
  [32, 72, 84, 84, 80, 47, 49, 46, 49, 13, 10].forEach byte
  let headers := Parse.many headerP
  byte 13
  byte 10
  { method = method.toList, target = target.toList, headers }

-- JSON, enough of it to read the bodies below: no escapes in text, whole
-- numbers only.

type Json =
  | JNull
  | JBool (bool: Bool)
  | JNumber (number: Nat)
  | JText (bytes: List Nat)
  | JList (items: List Json)
  | JObject (fields: List (List Nat, Json))

def isJsonSpace (b: Nat): Bool := b == 32 ∨ b == 10 ∨ b == 13 ∨ b == 9

@[tailrec]
def jsonText (acc bytes: List Nat): Option (List Nat, List Nat) := match bytes with
  | [34, ..rest] => Some (acc.reverse, rest)
  | [92, .._] => None
  | [b, ..rest] => if 32 ≤ b then jsonText [b, ..acc] rest else None
  | [] => None

@[tailrec]
def jsonNumber (value digits: Nat) (bytes: List Nat): (Nat, Nat, List Nat) := match bytes with
  | [b, ..rest] =>
    if 48 ≤ b ∧ b ≤ 57 then jsonNumber (value * 10 + (b - 48)) (digits + 1) rest else (value, digits, bytes)
  | [] => (value, digits, [])

def Json.value (fuel: Nat) (bytes: List Nat): Option (Json, List Nat) := match fuel with
  | 0 => None
  | Succ fuel =>
    match bytes.dropWhile isJsonSpace with
      | [110, 117, 108, 108, ..rest] => Some (JNull, rest)
      | [116, 114, 117, 101, ..rest] => Some (JBool True, rest)
      | [102, 97, 108, 115, 101, ..rest] => Some (JBool False, rest)
      | [34, ..rest] =>
        match jsonText [] rest with
          | Some (text, rest) => Some (JText text, rest)
          | None => None
      | [91, ..rest] =>
        match rest.dropWhile isJsonSpace with
          | [93, ..rest] => Some (JList [], rest)
          | rest => Json.items fuel [] rest
      | [123, ..rest] =>
        match rest.dropWhile isJsonSpace with
          | [125, ..rest] => Some (JObject [], rest)
          | rest => Json.fields fuel [] rest
      | rest =>
        match jsonNumber 0 0 rest with
          | (_, 0, _) => None
          | (number, _, rest) => Some (JNumber number, rest)

def Json.items (fuel: Nat) (acc: List Json) (bytes: List Nat): Option (Json, List Nat) := match fuel with
  | 0 => None
  | Succ fuel =>
    match Json.value fuel bytes with
      | None => None
      | Some (item, rest) =>
        match rest.dropWhile isJsonSpace with
          | [44, ..rest] => Json.items fuel [item, ..acc] rest
          | [93, ..rest] => Some (JList [item, ..acc].reverse, rest)
          | _ => None

def Json.fields (fuel: Nat) (acc: List (List Nat, Json)) (bytes: List Nat): Option (Json, List Nat) := match fuel with
  | 0 => None
  | Succ fuel =>
    match bytes.dropWhile isJsonSpace with
      | [34, ..rest] =>
        match jsonText [] rest with
          | None => None
          | Some (name, rest) =>
            match rest.dropWhile isJsonSpace with
              | [58, ..rest] =>
                match Json.value fuel rest with
                  | None => None
                  | Some (value, rest) =>
                    match rest.dropWhile isJsonSpace with
                      | [44, ..rest] => Json.fields fuel [(name, value), ..acc] rest
                      | [125, ..rest] => Some (JObject [(name, value), ..acc].reverse, rest)
                      | _ => None
              | _ => None
      | _ => None

def Json.parse (bytes: List Nat): Option Json := match Json.value bytes.length bytes with
  | Some (json, rest) => if (rest.dropWhile isJsonSpace).isEmpty then Some json else None
  | None => None

def Json.size: Json → Nat
  | JList items => items.length
  | JObject fields => fields.length
  | _ => 1

-- Inputs

def bytesOf (text: Text): List Nat := text.toList.map (.toNat)

def limits: Limits := { head = 8192, headers = 100, body = 2000000 }

--| A GET of 500 bytes, as a browser might send it.
def browserGet: Text :=
  "GET /parcels/1234567?fields=postcode,grams,pence HTTP/1.1\r\nHost: parcels.example.com\r\nUser-Agent: Mozilla/5.0 (Macintosh; Intel Mac OS X 10.15; rv:133.0) Gecko/20100101 Firefox/133.0\r\nAccept: application/json, text/plain, */*\r\nAccept-Language: en-GB,en;q=0.5\r\nAccept-Encoding: gzip, deflate, br\r\nAuthorization: Bearer eyJhbGciOiJIUzI1NiJ9.eyJzdWIiOiJhZGEifQ.c2lnbmF0dXJlLWdvZXMtaGVyZQ\r\nConnection: keep-alive\r\nReferer: https://parcels.example.com/track/1234567\r\nCache-Control: no-cache\r\nPragma: no-cache\r\n\r\n"

def curlGet: Text :=
  "GET /parcels/0 HTTP/1.1\r\nHost: 127.0.0.1:50848\r\nUser-Agent: curl/8.14.1\r\nAccept: */*\r\nAuthorization: Bearer s3cret\r\n\r\n"

def curlPost: Text :=
  "POST /quotes HTTP/1.1\r\nHost: 127.0.0.1:50850\r\nUser-Agent: curl/8.14.1\r\nAccept: */*\r\nContent-Type: application/json\r\nContent-Length: 35\r\n\r\n{\"postcode\":\"EH1 1AA\",\"grams\":1200}"

def curlChunked: Text :=
  "POST /quotes HTTP/1.1\r\nHost: 127.0.0.1:50853\r\nUser-Agent: curl/8.14.1\r\nAccept: */*\r\nTransfer-Encoding: chunked\r\nContent-Type: application/json\r\n\r\n23\r\n{\"postcode\":\"EH1 1AA\",\"grams\":1200}\r\n0\r\n\r\n"

--| A POST whose body is a JSON list of `count` bookings.
def bigPost (count: Nat): List Nat :=
  let body :=
    bytesOf ("[" ++ (List.replicate count "{\"postcode\":\"EH1 1AA\",\"grams\":1200}" |> Text.join ',') ++ "]")
  bytesOf
    "POST /quotes HTTP/1.1\r\nHost: 127.0.0.1\r\nContent-Type: application/json\r\nContent-Length: ${body.length}\r\n\r\n"
    ++ body

def Read.score: Read Request → Nat
  | Done request rest => request.head.headers.length + request.body.length + rest.length
  | More => 1000000
  | Bad status _ => status

def bodyOf: Read Request → List Nat
  | Done request _ => request.body
  | _ => []

-- What curl sent (docs/proposals/http.md, §8.1), and what must be refused

test "curl's GET" := (readRequest limits (bytesOf curlGet)).score == 4

test "curl's POST, by length" := (readRequest limits (bytesOf curlPost)).score == 5 + 35

test "curl's POST, chunked, has the same body" :=
  bodyOf (readRequest limits (bytesOf curlChunked)) == bodyOf (readRequest limits (bytesOf curlPost))

test "the body is JSON" := ((Json.parse (bodyOf (readRequest limits (bytesOf curlPost)))).map Json.size) == Some 2

test "half a request asks for more" := (readRequest limits (bytesOf curlPost |> .take 100)).score == 1000000

test "a body cut short asks for more" := (readRequest limits (bytesOf curlPost |> .take 160)).score == 1000000

test "a second request is left alone" := (readRequest limits (bytesOf (curlGet ++ curlGet))).score == 4 + 118

def readBack (limits: Limits) (bytes after: List Nat): Bool := match readRequest limits bytes with
  | Done request _ =>
    match readRequest limits (request.print ++ after) with
      | Done again rest => again.print == request.print ∧ rest == after
      | _ => False
  | _ => False

test "printed and read back" := readBack limits (bytesOf curlPost) [71, 69, 84]

test "printed and read back, with nothing after" := readBack limits (bytesOf browserGet) []

test "the scan stops at the limit" := [0, 3, 20, 114, 200].all (limit =>
  [curlGet, curlPost, "GET / HTTP/1.1\r\n"].all (text =>
    (headEnd 0 limit (bytesOf text)).shown == (headEnd 0 limit (bytesOf text |> .take (limit + 4))).shown))

def refusal (text: Text): Nat := (readRequest limits (bytesOf text)).score

test "both lengths" :=
  refusal "POST / HTTP/1.1\r\nHost: a\r\nContent-Length: 3\r\nTransfer-Encoding: chunked\r\n\r\n0\r\n\r\n" == 400

test "two lengths that differ" :=
  refusal "POST / HTTP/1.1\r\nHost: a\r\nContent-Length: 3\r\nContent-Length: 4\r\n\r\nabcd" == 400

test "a bare line feed" := refusal "GET / HTTP/1.1\nHost: a\r\n\r\n" == 400

test "a bare line feed in a header" := refusal "GET / HTTP/1.1\r\nHost: a\nX: b\r\n\r\n" == 400

test "a folded header" := refusal "GET / HTTP/1.1\r\nHost: a\r\nX: b\r\n c\r\n\r\n" == 400

test "a blank before the colon" := refusal "GET / HTTP/1.1\r\nHost : a\r\n\r\n" == 400

test "an encoding we don't read" :=
  refusal "POST / HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: gzip, chunked\r\n\r\n" == 501

test "a body over the limit" := refusal "POST / HTTP/1.1\r\nHost: a\r\nContent-Length: 2000001\r\n\r\n" == 413

test "a head over the limit" := refusal ("GET / HTTP/1.1\r\nX: " ++ Text.repeat "a" 9000) == 431

def headOf: Read Head → Option Head := match some | Done head _ => head

test "Parse reads the same head" :=
  (Parse.run (bytesOf browserGet) headP).toOption == headOf (readHead limits (bytesOf browserGet))

-- Timing: `reader MODE COUNT`

@[tailrec]
def handLoop (count: Nat) (bytes: List Nat) (acc: Nat): Nat := match count with
  | 0 => acc
  | Succ less =>
    handLoop less bytes (acc + (readRequest { head = 8192 + less, headers = 100, body = 2000000 } bytes).score)

@[tailrec]
def scanLoop (count: Nat) (bytes: List Nat) (acc: Nat): Nat := match count with
  | 0 => acc
  | Succ less =>
    scanLoop less bytes
      (match headEnd 0 (8192 + less) bytes with
        | Found length => acc + length
        | _ => acc)

@[tailrec]
def parseLoop (count: Nat) (bytes: List Nat) (acc: Nat): Nat := match count with
  | 0 => acc
  | Succ less =>
    parseLoop less bytes
      (match Parse.run bytes headP with
        | Ok head => acc + head.headers.length + less - less
        | Err _ => acc)

def main(): {IO} () := match IO.args() with
  | [mode, count] =>
    let n := count.toNat.getOr 0
    if mode == "hand" then
      IO.print "hand ${handLoop n (bytesOf browserGet) 0} over ${(bytesOf browserGet).length} bytes"
    else if mode == "scan" then IO.print "scan ${scanLoop n (bytesOf browserGet) 0}"
    else if mode == "parse" then IO.print "parse ${parseLoop n (bytesOf browserGet) 0}"
    else if mode == "build" then IO.print "built ${(bigPost n).length} bytes"
    else if mode == "read" then IO.print "read ${(readRequest limits (bigPost n)).score}"
    else if mode == "json" then IO.print "json ${(Json.parse (bodyOf (readRequest limits (bigPost n)))).map Json.size}"
    else IO.print "unknown mode"
  | _ => IO.print "reader MODE COUNT"
