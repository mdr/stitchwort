# HTTP for a service: from bytes to a route (SW-7652)

**Status:** a design paper, 23 December 2026 (Fable), approved as a paper by
D4177. Nothing here is built. It serves the first milestone: a service that
takes HTTP with JSON, computes, and answers HTTP with JSON, shown by `curl`.
The database and the outgoing HTTP client come later in the build order
(Matt, 23 Dec 2026), and every choice below is checked against them (§10).

**Built** (SW-7708, 23 Dec 2026): §2's reader and printer, in std's
`Http/Wire.sw`, as `Http.read` and `Response.toBytes`. Differences from the
text below: the reader gives the whole request, not the head first; it keeps
the unread bytes and reads them again from the front when more arrive,
instead of keeping its place; chunk extensions and trailers are refused, not
skipped; `Expect` is a 417; a header value that isn't UTF-8 is a 400. Where
§4.4 says nothing about the path, the reader refuses a bad escape and a
decoded control byte (NUL too) with 400, and leaves `+` in a query as it
is. A path has one spelling (D4185, SW-7746): an empty segment, a `.` or
`..` segment and an escape of an unreserved character are 400, and a slash
at the end is kept, so `/admin/` is not `/admin`.

**Read with [first-service.md](first-service.md)** (SW-7711, 23 Dec 2026),
which set the service papers side by side. Where they differed, the first
version takes one spelling; these are the orchestrator's choices for the first
version, easy to change, and not decisions of Matt's. Whether logging and
sign-in belong to the framework is undecided (D4181). Changed below, in §0 and
§4.4: a refusal is `Throw ApiError`, not `Http.Stop`; the JSON interface is
`Json.Codec`, as built; a test calls `Http.answer routes request`, which is
what the loop runs for each request; the first `main` is `Http.serve (port :=
8080) routes`. To read differently: §4.5's `refused` hook goes, since the
reader's own 400s, 413s and 408s are made by `ApiError.toResponse` like every
other refusal, and the router's 404 and 405 are thrown `ApiError`s;
`Http.answer` and `ApiError` are part of §11's stage 2; a handler's row is
`{Throw ApiError, Fail | e}` with `e` open. Not said anywhere and to be
settled by stage 2: whether `request.json` looks at `Content-Type` (the `curl
-d` of §0 sends `application/x-www-form-urlencoded`; first-service.md §6
suggests not looking), and the default body limit, given that reading JSON
holds about 140 bytes for each byte of body today.

Labels: **[run]** I ran it today with the papers' compiler (samples in
[http/](http/)); **[read]** from this repository; **[web]** from a page read
on 23 December 2026, linked in §9, through a tool that summarises pages, so
quotations should be checked against the source before they are copied on;
**[guess]** an estimate or a design claim with no measurement behind it.
Sizes are agent time.

Taken as given: `main` has `IO` only and a framework's runner turns its
abilities into `IO` (D4166); network connections first, HTTP written in
Stitchwort over them, no native code by users (D4168, D4174); `@[json]`
marks a type and a plain `Nat` in one is an error (D4170, D4175, D4176).
Logging, sign-in, errors to status codes and configuration are the sibling
paper's (SW-7653, `request-pipeline.md`); §4.5 says where it plugs in.

## 0. The page that stands alone

**The problem.** A Stitchwort program can't yet be reached over a network.
Between a TCP connection and "call this function with this parcel" there are
four things nobody has written: a type for bytes (input arrives today as a
list of numbers, about 70 bytes of memory for each byte read **[run]**); a
reader for HTTP/1.1 that can stop when the bytes run out and can't be
tricked about where a request ends; limits, so that one client can't fill
memory or hold the server for ever; and a way to say which function answers
which address.

**What you'd write.** A service that quotes a price. Lines marked NEW need
this paper's library; the rest is today's language.

```
@[json]
type QuoteRequest = { postcode: Text, grams: SafeNat }

@[json]
type Quote = { pence: SafeNat }

def quote (request: QuoteRequest): {Throw ApiError} Quote := …       -- a computation, no I/O

def routes: Http.Routes {Throw ApiError} := [                         -- NEW: routes are a list of values
  Route.on Post (Path.root |> .at "quotes") (request => Http.ok (quote (request.json QuoteRequest))),
  Route.on Get (Path.root |> .at "parcels" |> .hole ParcelId.hole) (id request => showParcel id request)
]

def main(): {IO, Fail, Partial} () := Http.serve (port := 8080) routes                        -- NEW

test "a quote" :=                                                     -- no network: `Http.answer` is a function
  (Http.answer routes (Http.Test.post "/quotes" { postcode = "IV27 4AA", grams = 1000 })).status == Status.ok
```

```
$ curl -s localhost:8080/quotes -d '{"postcode":"IV27 4AA","grams":1000}'
{"pence":1500}
$ curl -s -o /dev/null -w '%{http_code}\n' localhost:8080/quotes          # GET where only POST is
405
```

The second route's handler takes a `ParcelId`, not text: the route read it.
`/parcels/seven` is no parcel's address, so it is a 404 without the handler
running. The list of routes can be printed, as `GET /parcels/{id:
ParcelId}`, and later as an OpenAPI description. A route table of this shape
checks and runs today against the target program's controller
([http/routes.sw](http/routes.sw), 9 tests **[run]**).

**The recommendation.**

1. *`Bytes`* is a standard library type that is, to a proof, a list of
   bytes, and at run time one shared buffer with a start and a length, the
   way `Text` already is. Cutting a piece out copies nothing. Text to bytes
   always works; bytes to text gives `None` when they aren't UTF-8.
2. *The reader is written by hand*, in Stitchwort, as a value that is fed
   bytes and gives back "here is a request", "I need more" or "refuse with
   this status". It does no I/O, so the same reader is run by the server,
   by tests on recorded bytes, and later by the HTTP client. It is strict:
   anything two programs could read differently (two lengths, a bare line
   feed, a folded header) is refused with 400, which is where request
   smuggling comes from.
3. *Limits* are a record with defaults (8 KB request line, 32 KB of
   headers, 100 header lines, 1 MB body, 10 s to send the head), set in
   `Http.Config` and, for the body, per route.
4. *Routes are data with typed holes*, as above. A plain `match` on method
   and path still works, because all the server wants is a function from
   request to response.
5. *TLS and HTTP/2 are left to a proxy* in front. Lean's new standard
   library server makes the same cut **[web]**.

**What the experiment says.** The reader over today's lists, compiled with
`--optimize`: a 507-byte browser request costs 136,000 instructions, about 7
µs; std's `Parse` on the same head costs 203,000, about 12 µs; a 1 MB JSON
body costs 80 instructions a byte to take off the wire and 420 a byte to
parse, about 60 ms in all **[run]**. So the head is fast enough either way,
and the choice of a hand-written reader is about stopping and resuming, and
about being exact, not speed. JSON at 17 MB a second is the figure to
improve, and `Bytes` is the first step: every byte is a list cell today.

**The cost.** To the `curl` above: about 25 to 40 hours **[guess]**, of
which this paper's own parts (bytes 6 to 10, HTTP in memory 6 to 9, the
serving loop 3 to 5) are 15 to 24 and the rest is the host door and sockets
from host-abilities.md. The first server takes one connection at a time
and closes it after each answer, which is honest for a demonstration and
not for the open internet; the step after (4 to 6 hours) lets it hold many
connections, and needs no decision about concurrency, because a connection
waiting for its client's bytes is just a reader value in a table (§3.3).
Putting the computing service first moves about 20 to 30 hours (the
Postgres client, the HTTP client, outgoing connections) to after the
milestone; none of it is dropped, and §10 shows nothing is rebuilt.

## 1. Bytes

### 1.1 What we have

| | In a proof | At run time | Cut a piece | **For bytes** |
|---|---|---|---|---|
| `List Nat` (what `IO.readBytes` gives **[read: `core/IO.sw`]**) | itself | a cell per item | walk and copy | 74 MB held for a 1 MB request and the text it was made from **[run]** |
| `Array a` | `{ toList: List a }` **[read: `Array/Array.sw`]** | a counted buffer of values, changed in place when it has one owner **[read: `rt/src/value.rs`]** | `take`, `drop` copy | a whole value per byte; no pieces |
| `Text` | `MkText (List Char)` **[read]** | a shared buffer, a start and a length; a piece shares the buffer, and short pieces of long buffers are copied so a token doesn't keep a file alive **[read: `rt/src/text.rs`]** | constant time | counted in characters, must be valid text |

`Text` is the model. `Bytes` is the same design with nothing to validate.

### 1.2 The type

```
--| A number from 0 to 255.                                        -- NEW, all of §1.2, in std's core
type Byte = { value: Nat, small: value < 256 }

--| A run of bytes. To a proof, the list; at run time, a piece of a shared buffer.
type Bytes = { toList: List Byte }

def Bytes.length (bytes: Bytes): Nat
def Bytes.get (bytes: Bytes) (index: Nat): Option Byte
def Bytes.slice (bytes: Bytes) (from to: Nat): Bytes          -- no copy
def Bytes.take, Bytes.drop, Bytes.splitAt                     -- no copy
def Bytes.uncons (bytes: Bytes): Option (Byte, Bytes)          -- no copy: what a reader's loop uses
def Bytes.startsWith (bytes prefix: Bytes): Bool
def Bytes.find (bytes: Bytes) (from: Nat) (wanted: Bytes): Option Nat
def Bytes.span (bytes: Bytes) (passes: Byte → Bool): (Bytes, Bytes)
def Bytes.concat (pieces: List Bytes): Bytes                   -- one buffer of the total length, one copy
def Text.utf8 (text: Text): Bytes                              -- always works
def Bytes.toText (bytes: Bytes): Option Text                   -- None unless valid UTF-8
def Bytes.toTextLossy (bytes: Bytes): Text                     -- one U+FFFD for each maximal bad part; for logs
```

- **To a programmer** it is opaque in practice: built from text, from the
  network, or by `concat`; read by `uncons`, `span`, `find` and `slice`.
  `toList` is there, and is how a proof sees it.
- **To a proof** every function above is an ordinary definition on
  `toList` (`Bytes.slice` is `drop` then `take`, as `Text.slice` is
  **[read: `Text/Slice.sw`]**), so lemmas about lists carry over and nothing
  new is assumed. `Byte` carries its bound, so "a byte is under 256" needs
  no side condition. `Char` is built the same way **[read:
  compact-text.md]**.
- **In the kernel** it reduces as that record over a list: no new term
  form, no axioms. The runtime's natives are tied to the definitions by
  content hash, as `Array`'s and `Text`'s are. The checker keeps the plain
  list at first; proofs about megabytes of literal bytes aren't a use we
  have.
- **At run time**: a counted buffer of `u8`, a start, a length. A piece
  shares the buffer; `Text`'s rule for short pieces of long buffers
  applies. `Byte` is an inline number.
- **Literals.** No new syntax: `"HTTP/1.1".utf8` is a constant, computed
  once (constants are hoisted **[read: testing.md, "Measuring a probe"]**).
  A reader matching on leading bytes writes `bytes.startsWith "\r\n".utf8`
  or matches `bytes.uncons`. A `b"…"` literal can come later if this reads
  badly; nothing depends on it. Number literals as `Byte` patterns
  (`[13, 10, ..rest]`, which the experiment uses on `Nat` **[run]**) are a
  language gap (§13).
- **Invalid UTF-8.** `Bytes.toText` is strict (RFC 3629's rules: no
  overlong forms, no surrogates **[guess: not re-read today]**) and total,
  so the caller chooses: a JSON body that isn't UTF-8 is a 400; a log line
  uses `toTextLossy`. The law to prove with the type: `(Text.utf8
  text).toText = Some text`. `Char.utf8` exists already **[read:
  `core/IO.sw`]**.

### 1.3 Building a response without quadratic copying

Appending piece by piece copies everything so far each time. Three rules
avoid it, and none needs a builder type:

1. `Bytes.concat` takes all the pieces and copies each once. A response's
   head is twenty small pieces; the printer makes the list and calls it.
2. `Net.send` takes a list of pieces (the system's gathered write), so the
   head and a megabyte body are never joined.
3. `a ++ b` extends `a`'s buffer in place when `a` holds its only
   reference and the buffer has room, as `Array.push` does **[read]**; a
   loop that appends to its own accumulator is then linear. This is an
   optimisation, not a promise: the first two rules are what the printer
   uses.

JSON printing produces `Text` today. The end state prints JSON straight to
`Bytes` pieces; until then `Text.utf8` is one more pass over the body.

## 2. Reading a request

### 2.1 The shape: a value that is fed

```
type Http.Reader                                   -- NEW: where a connection's reading has got to

def Http.Reader.start (limits: Http.Limits): Http.Reader
def Http.Reader.feed (reader: Http.Reader) (bytes: Bytes): Http.Reader
def Http.Reader.next (reader: Http.Reader): (Http.Reading, Http.Reader)

type Http.Reading =
  | Head (head: Http.Head)                         -- the request line and headers; the body not yet read
  | Body (bytes: Bytes)                            -- the whole body, once asked for with a limit
  | NeedMore                                       -- feed me, then ask again
  | Refused (refusal: Http.Refusal)                -- a status, a reason, and "close the connection"
```

It performs nothing. Three states: looking for the end of the head;
counting a body of known length; reading chunks. It keeps how far it has
looked, so a client that sends one byte at a time costs one byte's work
each time, not a rescan. (The experiment restarts from the front, which is
quadratic for such a client; it measures the reading, not the resuming.)
The head is given before the body is read, so the server can find the
route, apply that route's body limit, and answer `Expect` (§2.4) first.

Lean's `Std.Http` has this shape (a machine with `feed`, `takeEvents` and
`takeOutput`, total transitions, I/O outside), and hyper's parser,
`httparse`, is a function over a buffer **[web]**.

**Why by hand, not `Parse`.** `Parse.run` wants the whole input, and its
failure doesn't say "ran out" as distinct from "wrong" **[read:
`Parse/Parse.sw`]**. Both could be added. But the head's grammar is three
loops over bytes with no choice points, the reader must be exact about
bytes that `Parse`'s error bookkeeping doesn't care about, and the
statements in §2.5 are far easier about first-order functions than through
a handler. Speed doesn't decide it: `Parse` is 1.5 times the hand reader
on a head **[run]**. `Parse` remains right for JSON and for header values
with structure (`Accept`, cookies).

### 2.2 What is read

- **Request line:** a method (a token, case kept), one space, a target,
  one space, `HTTP/1.1`, CRLF. `HTTP/1.0` is accepted and its connection
  closed after the answer; anything else is 505. The RFC lets a server skip
  an empty line before the request line **[web: RFC 9112 §2.2]**; we skip
  at most one.
- **Headers:** name, colon, optional blanks, value, optional blanks, CRLF;
  names are folded to lower case as they are read. A blank line ends them.
- **Body by `Content-Length`:** that many bytes, no more.
- **Body by `Transfer-Encoding: chunked`:** hex size, CRLF, bytes, CRLF,
  until a zero chunk and a blank line. The RFC requires a server to read
  chunked **[web: §7.1]**; `curl` sends it when asked **[run]**. Chunk
  extensions are skipped up to a small limit (the RFC says ignore them and
  limit them **[web]**); trailers are read against the header limit and
  dropped, never merged into the headers **[web: §7.1]**.
- **`Host`:** exactly one, or 400 **[web: §3.2]**.
- **Keep-alive:** after a request is answered the reader starts again on
  the bytes left over. `Connection: close` from the client, HTTP/1.0, or
  any refusal ends the connection after the answer **[web: §9.6]**.
- **Pipelining:** bytes after one request are the next one's; the reader
  never looks at them early (a test in the sample: "a second request is
  left alone" **[run]**). Answers go back in the order asked **[web:
  §9.3.2]**, which the loop gets for free by finishing one before reading
  the next.
- **A body the handler never wanted** (a 404, a 401): the RFC says read it
  all or close **[web: §9.3]**. We close, unless it is already in the
  buffer.

### 2.3 The rules that matter for safety

Request smuggling is two programs disagreeing about where a request ends:
a proxy passes one request, the server behind reads two, and the second is
the attacker's, run with someone else's connection. It comes from HTTP/1
having two ways to give a length **[web: PortSwigger]**. A server behind a
proxy is exactly where we plan to be (§7), so the rule is: **where two
readings are possible, refuse.** The RFC allows the tolerant reading in
several places; Go and hyper take some of them **[web]**. Each row below is
a test in [http/reader.sw](http/reader.sw) **[run]**.

| Case | RFC 9112 **[web]** | Go, hyper **[web]** | We |
|---|---|---|---|
| Both `Content-Length` and `Transfer-Encoding` | §6.3: may reject, or use the encoding and close | Go: uses the encoding, closes | 400, close |
| Two `Content-Length`s that differ, or not a number | §6.3: 400 and close | Go: refuses | 400, close |
| Two that agree | §6.3: allowed | Go: accepts | accept (one value) |
| A `Transfer-Encoding` other than exactly `chunked` | §6.1: 501 for an unknown coding; chunked must be last | Lean: 501 | 501, close |
| A bare LF ending a line | §2.2: may accept | hyper's parser accepts; Go appears to | 400 |
| A bare CR in a value | §2.2: invalid, or replace with a space | | 400 |
| A header folded onto a second line | §5.2: 400, or replace with spaces | Go: joins the lines; hyper's parser refuses | 400 |
| A blank between a header's name and its colon | §5.1: must be 400 | hyper's parser refuses | 400 |
| A line starting with a blank before the first header | §2.2: reject, or skip the line | | 400 |
| No `Host`, or two | §3.2: must be 400 | | 400 |
| A control byte or NUL in a value | (§5.5, not re-read) | | 400 |
| A chunk size over 8 hex digits, or past the body limit | §7.1: expect large numbers | | 413, close |

Duplicate headers in general are legal and kept in order; `headers.get`
gives the first and `headers.getAll` all of them. The reader itself
refuses duplicates only of the headers it acts on: `Host`,
`Content-Length` (unless equal), `Transfer-Encoding`.

Every refusal closes the connection. After a refused request nothing more
is read from it, since where the next one starts is exactly what was in
doubt.

### 2.4 `Expect: 100-continue`

`curl` with this header sent its 179-byte head and then waited for the
server, sending no body for the second I listened **[run]**. The RFC: answer
at once with a final status or with `100 Continue`, and never wait for the
body before sending the 100 **[web: RFC 9110 §10.1.1]**. Since the reader
hands over the head first, the loop routes on it, and then either sends the
final answer (404, 405, 413 from the declared length, and whatever the
pipeline decides from headers alone, such as 401) and closes, or sends
`100 Continue` and asks the reader for the body. The handler never sees
any of this.

Built (SW-8456) for what the reader refuses from the head: 413 from the
declared length, 400, 417 for another expectation. A 404, a 405 or a 401 is
still decided once the body has arrived, since a route is given the whole
request.

### 2.5 What would be worth proving

Two statements are type-checked against the experiment's reader, not
proved **[run: `NeverPastTheLimit`, `ReadsBack` in reader.sw]**. A third is
about the printer.

**(a) The reader never looks past the limit.** A client can't make the
server scan an endless head:

```
def NeverPastTheLimit: Prop :=
  ∀ (limit: Nat) (bytes: List Nat) => headEnd 0 limit bytes = headEnd 0 limit (bytes.take (limit + 4))
```

The answer depends only on the first `limit + 4` bytes. Small: an induction
over one loop, 1 to 2 hours **[guess]**. The same statement for the body
("at most `Content-Length` bytes are taken, and the rest is returned
untouched") is the second half of (b). A test checks instances of it
**[run]**.

**(b) Printed and read back is the same request, and the bytes after it
are left alone:**

```
def ReadsBack (printable: Limits → Request → Prop): Prop :=
  ∀ (limits: Limits) (request: Request) (after: List Nat) =>
    printable limits request → readRequest limits (request.print ++ after) = Done request after
```

`printable` is the honest part, and writing it is most of the work: the
method is a non-empty token; the target is non-empty with no blank or
control byte; each header's name is a non-empty lower-case token and its
value has no control byte and no blank at either end; `Host` is there
once; the body's length is given by exactly one `Content-Length` (or the
body is empty with none); and everything is within the limits. With the
real types of §4 most of those clauses are the types' own invariants, so
the statement shrinks to "for every `Request` within the limits". What it
buys: the reader accepts everything our own client will send (§10), the
reader and printer agree on framing, so *we* can never be the confused
party behind another Stitchwort hop, and `after` untouched is the
no-smuggling property in one direction. It does not say we agree with
nginx; only strictness (§2.3) and tests against recorded bytes address
that. Size: 8 to 15 hours **[guess]**, and the first proof of this kind
over the hand-written loops; no published proof of an HTTP/1.1 reader
turned up to copy (EverParse proves "parsing is the inverse of
serialization" for TLS and other binary formats, not HTTP **[web]**).

**(c) A printed response's head has no line end inside a header.** Response
splitting is a handler copying a request's text into a header and so
writing a second response. With §4's `HeaderValue` this is a property of
the type, shown working in [http/headers.sw](http/headers.sw) **[run]**;
the theorem is that `Response.print`'s head, cut at CRLFs, is exactly the
status line, the headers and one blank line. 2 to 3 hours **[guess]**.

I'd prove (a) and (c) with the code and treat (b) as its own stage with a
stop rule (§11): they are cheap and each is a security claim a user can
repeat. (b) is the one that makes a good story, and question 4 asks.

## 3. Limits and slow clients

### 3.1 Sizes

| Limit | Default | When passed | Others' defaults **[web]** |
|---|---|---|---|
| Request line | 8,192 bytes | 414 for a long target; 501 for a long method (RFC 9112 §3) | RFC: support at least 8,000; Lean 8,192 |
| All headers | 32 KiB | 431 | Lean 64 KiB; Go 1 MiB; hyper's buffer about 400 KB |
| Header lines | 100 | 431 | hyper 100 |
| Body | 1 MiB, or the route's own | 413: from `Content-Length` before any body is read; for chunked, when the running total passes it | axum 2 MB; Lean 64 MiB; Go none unless `MaxBytesReader` is used |
| Chunk extensions, trailers | 1 KiB, 20 lines | 400 | Lean 16 extensions, 20 trailers |

1 MiB is a deliberately low default for a JSON service; a route that takes
uploads says so (`Route.on … |> .maxBody (10 * mebibyte)`). Every refusal
is answered with its status, `Connection: close` and a short body, then
the connection is closed.

### 3.2 Time

| Limit | Default | When passed |
|---|---|---|
| The head, from the first byte to the blank line | 10 s | 408, close |
| The body, as a floor on speed: 1 KiB/s after the first 5 s | | 408, close |
| Idle between requests on a kept connection | 30 s | close, silently |
| Writing the answer | 30 s without progress | close |

Go separates the same four (`ReadHeaderTimeout`, `ReadTimeout`,
`WriteTimeout`, `IdleTimeout`); hyper's header timeout and warp's are 30 s,
and warp's is explicitly its slow-client bound **[web]**. Time spent in the
handler is not the reader's business: a time limit on the work is
concurrency.md's `Task.within`, and the sibling paper's to place.

**Where they are set.** `Http.Limits` is a record with these defaults,
inside `Http.Config`; `Http.Config.fromEnvironment` reads overrides (the
sibling paper owns how configuration is read). The body size alone can be
set per route. They are plain data, so a test runs the reader with a limit
of 20 bytes.

### 3.3 Who waits for what

With the computing service first, a request waits for one thing: its own
client's bytes. That is still enough to need care.

- **One connection at a time, kept open,** is not good enough even for a
  demonstration: a browser or a proxy keeps its connection open after the
  answer, and everyone else waits behind an idle connection until the idle
  limit. One slow client is the same.
- **Stage one therefore closes after every answer** (`Connection: close`),
  with a deadline on each read. `curl` works; a second client waits at
  most for the first's request, bounded by the head limit of 10 s. Ten slow
  clients can hold the server for 100 s, so this version is for a laptop
  or behind a proxy that reads the whole request before passing it on
  (nginx is said to; **not verified**, §14).
- **Stage two holds many connections on one thread**, and needs nothing
  from the concurrency design, which is not decided. While a connection
  waits for its client, all there is to keep is its `Http.Reader`, an
  ordinary value. The loop keeps a table from socket to reader and asks
  the host one question: which of these has bytes, or is new, or has run
  out of time? That is one more `Net` operation (§10.1), and the loop is
  about 60 lines of Stitchwort **[guess]**. Keep-alive is switched on in
  this stage, because an idle connection now costs a table entry.
- **A request that computes** holds the thread while it does. That is the
  position concurrency.md already describes (a step budget per request,
  workers to divide the harm), and nothing here changes it.
- **Parking** (keeping the rest of a *handler* while it waits for a
  database or another service) is only needed once handlers wait for
  something, which is the later stages. When it comes, the table's entries
  gain a second kind, "a handler waiting for call 17", beside "a reader
  waiting for bytes"; the loop is the same loop.

So my recommendation is the order *close per request, then many
connections with keep-alive*, both before any database, and both without
choosing a concurrency model.

## 4. Types

The rule: strict where a wrong value could corrupt the wire or lose a
request; plain where strictness would only be ceremony.

### 4.1 Method

```
type Http.Method = | Get | Head | Post | Put | Patch | Delete | Options | Other (token: Text)
```

Closed enough for `match` to be pleasant and exhaustive, open enough not
to refuse WebDAV. `Head` is answered by running the `Get` route and
dropping the body (Go does this **[web]**); a route can't be declared on
`Other`, so such a request is 405 or 404 by §5.4.

### 4.2 Status

```
type Http.Status = { code: Nat, final: 200 ≤ code ∧ code ≤ 599 }
def Status.ok: Status                -- and created, noContent, badRequest, notFound, … for the common thirty
def Status.of (code: Nat) [auto final: 200 ≤ code ∧ code ≤ 599]: Status       -- `Status.of 418`
```

Named constants for what people use; any other number with a check done by
the compiler on a literal. 1xx is out of the type: `100 Continue` belongs
to the loop, and a handler that could return it would hang a client.
layered.sw's `status: Nat` becomes `status: Status`, with its literals
unchanged in meaning (`Status.of 422`).

### 4.3 Headers

```
type Http.HeaderName      -- a lower-case token
type Http.HeaderValue     -- text with no control characters, so no line end
type Http.Headers         -- names and values in order; duplicates kept

def Headers.get (headers: Headers) (name: Text): Option Text       -- name compared without case
def Headers.getAll (headers: Headers) (name: Text): List Text
def Response.withHeader (response: Response) (name: Text) (value: Text)
    [auto name: HeaderName.Settable name] [auto clean: HeaderValue.Clean value]: Response
def HeaderValue.parse (text: Text): Option HeaderValue             -- for a value made at run time
```

Reading is by plain text and can't fail. Writing a literal is as plain as
it could be, `response.withHeader "content-type" "application/json"`, and
is checked when compiled; a literal with a line end in it does not compile
(`E-AUTO-FALSE`: "`Clean "a\r\nSet-Cookie: x"` is false" **[run:
http/headers-refused.sw]**). A value computed at run time goes through
`HeaderValue.parse`, which is where a request's text copied into a header
is caught **[run: http/headers.sw]**. `Settable` excludes the headers that
frame a message (`content-length`, `transfer-encoding`, `connection`): the
printer writes those from the body it has, and no handler can contradict
it.

Header values are read as text only if every byte is printable ASCII, a
space or a tab; other bytes are a 400. That is stricter than the RFC, which
allows bytes above 127 as opaque data **[guess: RFC 9110 §5.5, not re-read
today]**; it keeps `Text` honest and removes a way for two readers to
differ. If it bites a real client, the fix is a `HeaderValue` over `Bytes`
with a text view.

### 4.4 Request and response

```
type Http.Request = {
  method: Method,
  path: List Text,          -- segments, percent-decoded after splitting on `/`
  query: Http.Query,        -- names and values in order, decoded
  headers: Headers,
  body: Bytes,
  target: Text              -- as sent, for logs
}

type Http.Response = { status: Status, headers: Headers, body: Bytes }

def Http.ok (value: a) [Json.Codec a]: Response          -- `content-type: application/json`, the encoded body
def Request.json (request: Request) (as: Type) [Json.Codec as]: {Throw ApiError} as
```

- **The path** is split first and decoded second, so `%2F` can't make a
  segment, and a segment that isn't UTF-8 after decoding is a 400. `..`
  arrives as a segment like any other and matches no route; nothing is
  normalised, because nothing maps paths to files.
- **The target** must be origin form (`/path?query`). The RFC also
  requires servers to accept the absolute form **[guess: RFC 9112 §3.2.2,
  not re-read today]**; the reader will accept it and use its path.
- **`Head`** (§2.1) is a request without its body: what the router and the
  pipeline's early checks see.
- layered.sw's `Request` has `method`, `path`, `headers`, `body`; its
  `match` on `(request.method, request.path)` and its
  `request.headers.lookup "authorization"` stay as they are, with `lookup`
  spelt `get`.

### 4.5 Where the pipeline plugs in

The server takes one function, `respond: Request → {e} Response`, for
whatever row `e` the framework's runner handles (D4166). A router makes
such a function from routes; the sibling paper's pipeline (logging,
sign-in, errors to statuses) is functions from such a function to another.
Two more hooks, both with defaults: `early: Head → {e} Option Response`,
run before the body is read (a 401 from headers alone, §2.4), and
`refused: Http.Refusal → Response`, so the reader's own 400s, 413s and
408s get the service's error body and log line. `Http.Stop` in the first
page's code is the sibling paper's "stop with this response", by whatever
name it chooses.

### 4.6 Bodies: whole first, streamed not ruled out

The first version gives the handler the whole body as `Bytes` and takes
the whole response body. For JSON under a megabyte that is what everyone
does (axum's `Json` extractor reads the whole body, capped at 2 MB);
mist and http4s make streaming the base case **[web]**, and http4s is on
microservices.md's list of things to avoid for what that does to every
signature.

What keeps streaming possible later, and must be right in the first
version:

1. The reader hands over the head before the body (§2.1), and the loop
   picks the route before reading the body. So a route can later say "I
   read my own body", and get it as an ability (`Http.Body.next: () →
   Option Bytes`) the loop answers from the reader, without any existing
   handler changing.
2. `Response.body` is `Bytes` in the type above. For streamed responses
   (a large export, server-sent events) the end state is a second
   constructor, a function the loop calls for each piece, written as
   chunked. That change touches code that builds a `Response` record
   directly, so handlers should build responses with `Http.ok` and
   friends, and the record's fields should be read-only outside the
   library. That is the one thing I would do now for streaming's sake.
3. The printer always writes `Content-Length` for a whole body, and is the
   only writer of framing headers (§4.3), so chunked output is its
   decision alone.

## 5. Routes

All three styles below are written out against layered.sw's own service
and controller, unchanged above a marker line, in
[http/routes.sw](http/routes.sw), and give the same answers to the same
requests **[run: 9 tests]**.

### 5.1 A `match` on method and segments

```
def routes (tokens: Map Text UserId) (request: Request): {Parcels, Courier, Log, Throw ApiError} Response :=
  match (request.method, request.path) with
    | (Post, ["parcels"]) => ParcelController.book tokens request
    | (Get, ["parcels", id]) => ParcelController.show tokens id request
    | _ => throw notFound
```

This is layered.sw today, and wisp's and http4s's style **[web]**. It
needs no library and reads perfectly at this size. What it can't do:

- say 405. `GET /parcels` falls to the last arm and is a 404 **[run: "the
  match can only say 404"]**. The RFC wants 405 with an `Allow` header
  listing the methods that would work **[web: RFC 9110 §15.5.6]**, and the
  arms can't be asked. wisp has you write `require_method` inside each
  path's arm **[web]**;
- be listed: there is no value to print routes or documentation from;
- type a hole: `id` is `Text`, and each handler converts and picks its own
  failure (`ParcelController.show` has a line for it).

### 5.2 A text pattern with named holes

```
Route.text Get "/parcels/{id}" (holes request => ParcelController.show tokens ((holes.lookup "id").getOr "") request)
```

Go 1.22's `"GET /posts/{id}"` with `req.PathValue("id")` and axum's
`"/path/{user_id}"` **[web]**. Routes are data, so 405 and listing work. But the name in
the pattern and the name the handler asks for are two strings: a
misspelling is found by a request (axum answers 500 for a hole count that
doesn't match its extractor **[web]**), and holes are still text.
Checking the pattern at compile time would need macros or a literal
syntax of its own.

### 5.3 A pattern that is a value, with typed holes (recommended)

```
def parcelId: Hole ParcelId := { name = "id", kind = "ParcelId", read = text => text.toNat.map ParcelId }

def parcelRoutes (tokens: Map Text UserId): List (Route (Request → {Parcels, Courier, Log, Throw ApiError} Response)) := [
  Route.on Post (Path.root |> .at "quotes") QuoteController.quote,
  Route.on Post (Path.root |> .at "parcels") (ParcelController.book tokens),
  Route.on Get (Path.root |> .at "parcels" |> .hole parcelId) (id request =>
    ParcelController.showById tokens id request)
]
```

`Path.root |> .at "parcels" |> .hole parcelId` has the type `Path (ParcelId
→ h) h`: a pattern that wants a handler taking a `ParcelId`. Give it a
handler taking `Text`, or two holes and a one-argument handler, and it
doesn't compile. This is Elm's URL parser (`s "parcels" </> int`), with
ordinary functions where Elm has operators **[web]**; the whole mechanism
is three definitions and 25 lines, with no type-level programming and no
new language feature **[run]**. Servant gets the same safety by making
the whole API a type **[web]**, which microservices.md lists under
"avoid".

What it gives, each shown in the sample **[run]**:

- handlers take typed values: `showById` loses the line that parsed the id
  and chose the failure;
- `Routes.find` answers `Handler`, `WrongMethod allowed` or `NoSuchPath`,
  so 405 with its `Allow` list is automatic;
- `Routes.describe` prints `["POST /quotes", "POST /parcels", "GET
  /parcels/{id: ParcelId}"]`. An OpenAPI description is this plus the
  body types' shapes, which `@[json]`'s derivation will have
  (deriving-from-shape.md); a route would carry them as data when
  declared with `.body Booking`. Not built here;
- handlers with different ability rows sit in one list without wrappers:
  `QuoteController.quote` needs only `Throw ApiError`, `book` four
  abilities, and the list's row is the widest **[run]**.

What it costs: a reader must learn `Path`; error messages for a
mismatched handler will mention `Path (ParcelId → h) h` and need to be
good; every handler in one list shares one row, so a service whose route
groups need different handlers composes two lists, each handled into the
common row. And the `match` style remains available, since
`routes.respond` and a hand-written function have the same type.

### 5.4 The answers

| Case | Answer |
|---|---|
| No route's path fits | 404 |
| A path fits, the method doesn't | 405, with `Allow` |
| `HEAD` where `GET` is routed | the `GET` answer without its body |
| `OPTIONS` on a routed path | 204 with `Allow` |
| A hole doesn't read (`/parcels/seven`) | 404: that path names nothing. axum says 400 **[web]**; I prefer 404 because the hole's type is part of which addresses exist, and it is what the `match` style does today **[run]** |
| A required query parameter is missing or doesn't read | 400, naming the parameter: the address exists and the request is wrong. axum also says 400 **[web]** |
| The body isn't JSON | 400 |
| The body is JSON of the wrong shape, or fails a type's own check (a weight of 5 tonnes) | 422, as layered.sw's `WeightRefused` and axum **[web]** |
| The body is too long | 413, before the handler |

The error *body*'s shape (layered.sw's `code`, `message`, `details`) is
the sibling paper's; these rows only fix the status.

**Query parameters** are declared on the route like holes, and feed the
handler the same way: `|> .query (Query.optional "limit" Hole.nat)` adds
an `Option Nat` argument, `Query.required` an argument that is a 400 when
absent, `Query.all` a list. The encoding is the one `Path.hole` uses
**[guess: not in the sample]**. A handler can always read
`request.query` directly instead.

## 6. Testing without a network

Three levels, none needing a socket; the first two work today in the
samples.

1. **The test client: call the function.** `respond` is `Request → {e}
   Response`, so a test builds a request and reads the response, with the
   service's abilities handled by fakes, exactly as layered.sw's tests do
   **[run]**. `Http.Test.get "/parcels/0"`, `Http.Test.post "/quotes"
   value` and `.withHeader` build requests; `response.json Quote` reads
   one. wisp's `simulate`, http4s's `orNotFound.run` and Go's
   `httptest.NewRecorder` are this **[web]**.
2. **Recorded bytes: feed the reader.** What `curl 8.14.1` sent to a
   listener of mine on 127.0.0.1 (since closed) is in reader.sw as text,
   and the tests read it: a GET of 118 bytes, a POST of 173 by length, the
   same POST chunked in 192, and the request cut at 100 and at 160 bytes
   asking for more **[run]**. `Http.Test.overBytes respond bytes` runs
   reader, router, handler and printer and gives the answer's bytes, so a
   test can say "these two requests in one packet get these two answers
   in order".
3. **Faults: a scripted connection.** A fake `Net` whose `receive` hands
   out a script, one piece at a time, with `Stalls` and `Closes` entries
   and a clock that only the script moves. Tests then say: the head
   arrives a byte at a time and is still read; the client stalls after 5
   bytes and gets a 408 at 10 s; the client closes mid-body and the handler
   never runs; the client stops reading and the write gives up. This is
   the fake `Net` host-abilities.md §5.1 already describes for a Postgres
   client, and the clock is concurrency.md's simulated one. It needs
   `Net` as an ability, nothing more.

A conformance test over a real loopback socket (host-abilities.md §4.2)
belongs to the host's own tests, not to a service's.

## 7. Outside HTTP itself

**TLS: a proxy in front, for incoming connections.** Writing TLS in
Stitchwort is the "never our own cryptography" case (microservices.md
§4), and binding a TLS library is native code in the runtime with its own
update duty. A service in a container almost always has a load balancer
or sidecar ending TLS already. Lean's `Std.Http` page describes an
HTTP/1.1 server and mentions no TLS **[web]**. The cost: the proxy's
reading of a request and ours must agree, which is why §2.3 is strict;
and the client's address arrives in a header (`Forwarded`,
`X-Forwarded-For`) that is only to be believed from the proxy, a
configuration matter for the sibling paper.

Outgoing TLS is a different question and a later one: the HTTP client
(§10) will need to call `https://` addresses, and a proxy doesn't help
there in the same way. host-abilities.md's "TLS later, as a flag on
`connect`" is the place, and it is the one piece of host cryptography the
later stages need.

**HTTP/2 and HTTP/3: left out.** HTTP/2 is a binary framing with
multiplexed streams, per-stream flow control and header compression
state: a second protocol implementation larger than the first, whose
benefit (many requests on one connection from a browser) goes to the
proxy's clients; the proxy speaks HTTP/1.1 to us with keep-alive. What
must not be ruled out: `Request` and `Response` say nothing about
framing (§4.3 keeps framing headers out of handlers' hands), so a second
reader and printer could produce and consume the same types. gRPC needs
HTTP/2 end to end; it is out of scope with it.

**Also out, for now:** WebSockets and server-sent events (they need
streamed bodies, §4.6); compression (the proxy's); `multipart/form-data`
(a library over `Bytes` when someone uploads a file); cookies beyond
reading the header (the sibling's sign-in may want them).

## 8. The experiments

### 8.1 What `curl` sends

A Python listener on a free port of 127.0.0.1 accepted one connection per
run, saved what arrived, answered and closed; nothing is left running
**[run]**. `curl 8.14.1`:

| Request | Bytes | Note |
|---|---|---|
| `GET /parcels/0` with a bearer token | 118 | `Host`, `User-Agent`, `Accept: */*`, the token |
| `POST /quotes -d '{…}'` | 173 | `Content-Length: 35`; 138 of head |
| the same with `Transfer-Encoding: chunked` | 192 | one chunk `23\r\n…\r\n`, then `0\r\n\r\n` |
| a 2,000-byte POST with `Expect: 100-continue` | 179 | the head only; no body within 1 s |

### 8.2 The reader

[http/reader.sw](http/reader.sw): the reader of §2 over `List Nat` (scan
for the head's end, request line, headers, framing by §2.3's rules, body
by length and chunked, a printer), the same head with std's `Parse`, and
a small JSON reader (no escapes, whole numbers). 20 tests pass **[run]**.
It checked after two small corrections (a `=` for `:=`, a wrong method
name) and its first 18 tests passed the first time they ran, which says
something for the language at this kind of code.

Built with `build --native --optimize`, counted with `/usr/bin/time -l`
(instructions retired), start-up (21.1 M) taken off, 20,000 repetitions
for the head rows. The machine's load was about 6, so times are rough and
the instruction counts are the figures **[run]**:

| What | Instructions | Per byte | Time |
|---|---|---|---|
| Hand reader, a 507-byte browser GET (11 headers), whole request | 135,800 | 268 | about 7 µs |
| of which finding the head's end | 18,600 | 37 | about 1 µs |
| `Parse`, the same head (no framing check) | 203,100 | 401 | about 12 µs |
| 1 MB POST: head, then the body taken by length | 83.4 M | 80 | under 10 ms |
| that body parsed as JSON (29,127 objects of two fields) | 438.9 M more | 419 | about 60 ms |
| Memory held for the 1 MB request as lists | 74 MB | 70 bytes | |

Reading the figures:

- **The head is fast enough by either route.** host-abilities.md's stop
  test for writing HTTP in Stitchwort was "over about 50 µs of our own
  time a request"; a head is 7 µs, and a small request with its JSON and
  an answer will be perhaps 15 to 25 µs **[guess]**. D4168's choice
  stands.
- **`Parse` costs half as much again as the hand reader,** less than I
  expected from a handler per token. It doesn't decide §2.1.
- **Per byte, the reader is slow** by the standard of such code (a C
  parser spends a few instructions a byte; 268 is two orders more
  **[guess on C]**). The cost is in the shape of the experiment: each
  byte is a list cell matched, tested against twelve ranges with
  arbitrary-size number comparisons, consed onto an accumulator and
  reversed. `Bytes` removes the cells and the copies (`span` gives a
  piece, not a new list); a table of byte classes removes the range
  tests. Finding the head's end at 37 a byte is the floor for a loop of
  this kind today.
- **JSON is where a computing service's time goes**: 60 ms for a megabyte
  is 17 MB a second, against hundreds for ordinary parsers **[guess]**.
  For the milestone's 35-byte bodies it is 15,000 instructions and
  doesn't matter. For large bodies it is the first thing to measure
  again once `Bytes` exists, with a real `Std.Json` (escapes, numbers by
  json-numbers.md's rules), and its target is the stop rule of stage 2
  (§11). Printing JSON wasn't measured: there is no printer to bytes to
  measure.
- **70 bytes of memory per byte** is why `Bytes` comes first.

### 8.3 Routes and headers

[http/routes.sw](http/routes.sw): layered.sw with its `main` removed and
the three route styles added; 9 tests **[run]**.
[http/headers.sw](http/headers.sw): the checked header value; 2 tests
**[run]**. [http/headers-refused.sw](http/headers-refused.sw) is meant to
be refused, and is, with `E-AUTO-FALSE` **[run]**.

## 9. What others do

Each fact was read on the linked page on 23 December 2026.

| Who | What I took | Page |
|---|---|---|
| RFC 9112, 9110, 6585 | every rule in §2 and the statuses in §3 and §5 | [rfc9112](https://www.rfc-editor.org/rfc/rfc9112.html), [rfc9110](https://www.rfc-editor.org/rfc/rfc9110.html), [rfc6585](https://www.rfc-editor.org/rfc/rfc6585.html) |
| PortSwigger | smuggling comes from two ways to give a length; CL.TE, TE.CL, TE.TE | [request smuggling](https://portswigger.net/web-security/request-smuggling) |
| Lean 4 `Std.Http` | an HTTP/1.1 server in the language: a state machine fed bytes, I/O outside, used in both directions (server receiving, client sending); limits as a config record with the defaults quoted in §3; 501 for unknown codings; moved out of `Internal` in v4.31.0. `ByteArray` is "like `Array UInt8`" with a packed buffer, `ByteSlice` a view without copying | [Std.Http](https://lean-lang.org/doc/api/Std/Http.html), [H1](https://lean-lang.org/doc/api/Std/Http/Protocol/H1.html), [H1 Config](https://lean-lang.org/doc/api/Std/Http/Protocol/H1/Config.html), [v4.31.0](https://lean-lang.org/doc/reference/latest/releases/v4.31.0/), [byte arrays](https://lean-lang.org/doc/reference/latest/Basic-Types/Byte-Arrays/) |
| hyper, httparse, bytes | defaults (100 headers, about 400 kB buffer, 30 s header timeout); `Bytes` as "a cheaply cloneable and sliceable chunk of contiguous memory"; httparse accepts a bare LF, refuses request folding and a blank before the colon | [Builder](https://docs.rs/hyper/latest/hyper/server/conn/http1/struct.Builder.html), [Bytes](https://docs.rs/bytes/latest/bytes/struct.Bytes.html), [httparse source](https://raw.githubusercontent.com/seanmonstar/httparse/master/src/lib.rs) |
| axum | `"/path/{user_id}"` routes, extractors in order with the body last, 2 MB body default; rejections: JSON syntax 400, JSON data 422, missing content type 415, query 400, path 400 (500 for a wrong hole count); 405 with `Allow` | [extract](https://docs.rs/axum/latest/axum/extract/index.html), [rejections](https://docs.rs/axum/latest/src/axum/extract/rejection.rs.html), [path](https://docs.rs/axum/latest/src/axum/extract/path/mod.rs.html), [MethodRouter](https://docs.rs/axum/latest/axum/routing/method_routing/struct.MethodRouter.html) |
| Go `net/http` | four timeouts and what each covers; `DefaultMaxHeaderBytes` 1 MiB; `MaxBytesReader`; patterns `"GET /posts/{id}"`, most specific wins, 405 with `Allow`, GET matches HEAD; `httptest`; both lengths: the encoding wins and the connection closes; folded headers joined | [net/http](https://pkg.go.dev/net/http), [routing](https://go.dev/blog/routing-enhancements), [httptest](https://pkg.go.dev/net/http/httptest), [transfer.go](https://raw.githubusercontent.com/golang/go/master/src/net/http/transfer.go), [textproto](https://raw.githubusercontent.com/golang/go/master/src/net/textproto/reader.go) |
| warp, servant | 30 s timeout as the slow-client bound, not counting the application's time; an API as a type with `Capture`, `QueryParam`, `ReqBody`, from which servers, clients and docs derive | [warp](https://hackage-content.haskell.org/package/warp-3.4.22/docs/Network-Wai-Handler-Warp.html), [servant](https://docs.servant.dev/en/latest/tutorial/ApiType.html) |
| Gleam: wisp, mist | `path_segments`, `require_method` (405), `method_not_allowed(allowed:)`, `set_max_body_size` (413); `wisp/simulate` for tests; mist doesn't pull the body from the socket until asked; `BitArray` | [wisp](https://wisp.hexdocs.pm/wisp.html), [simulate](https://wisp.hexdocs.pm/wisp/simulate.html), [mist](https://mist.hexdocs.pm/mist.html), [bit arrays](https://tour.gleam.run/data-types/bit-arrays/) |
| Elm `elm/url` | typed path parsers: `s`, `int`, `string`, `</>`, `oneOf`, `map`, `<?>`; `Parser (a -> b) b` is §5.3's `Path` | [Url.Parser source](https://raw.githubusercontent.com/elm/url/master/src/Url/Parser.elm) |
| http4s | `case GET -> Root / "hello" / name`, `IntVar`, query matchers; tests call the routes with no server; bodies are streams | [dsl](https://http4s.org/v0.23/docs/dsl.html) |
| OCaml Dream | `Dream.router [ Dream.get "/" … ]`, built on the http/af family | [README](https://github.com/aantron/dream) |
| EverParse; Hale | parsers proved inverse to serialisers and non-malleable, for binary formats; a Lean project with theorems on HTTP semantics and HTTP/2 frames, no HTTP/1.1 reader proof claimed | [EverParse](https://www.microsoft.com/en-us/research/publication/everparse/), [Hale](https://typednotes.github.io/hale/blog/02-http-standard-enforced-by-types.html) |

Where we differ from all of them on purpose: stricter reading than Go or
hyper (§2.3), because our intended place is behind a proxy; and typed
holes without a type-level API.

## 10. The later stages, checked now

The build order puts the database and the HTTP client after the first
milestone. Each choice above against them, with what the first version
must already have right so nothing is rebuilt:

| Choice | The HTTP client | Database connections | Handlers that wait (parking, undecided) | Must be right in version one |
|---|---|---|---|---|
| `Bytes` | request and response bodies are the same type | the Postgres protocol is length-prefixed binary: `slice` and big-endian reads on `Bytes` | a parked value holds pieces, which are small | pieces without copying; `concat`; reads of 2 and 4 byte numbers |
| `Net` | adds `connect` (and TLS on it, §7) | the same `connect` | waiting becomes "which call finished" | `receive` gives what has arrived and never waits for a full message; `send` takes pieces; sockets are handles (host-abilities.md §4.3) |
| The reader | the same machine reads a response: a status line where the request line is, and one more way to end a body (the connection closing). Lean's machine is direction-aware in this way **[web]** | not used | a reader at rest is a value already | head and body reading are separate functions over one header reader; nothing assumes "request" below the first line |
| The printer | prints requests: the same header and body code | not used | | the printer owns the framing headers |
| `Headers`, `Method`, `Status` | shared as they are | | | no server-only fields |
| `Request`, `Response` | the client's call is `Request → {Http.Client} Response`, with an absolute target | | | `Response` built through functions (§4.6) |
| The serve loop | not involved: `Courier.overHttp` is a handler inside `respond` | not involved: `Parcels.inSql` likewise | the table gains a second kind of entry (§3.3); `respond`'s type is unchanged | the loop is a table of connections from stage two, not a recursion per connection |
| Route handlers' types | | | a handler's row gains `Task` only where it forks or sets a time limit (concurrency.md §7.1) | the route list is generic in its row |

**layered.sw's controller needs no change when they arrive.** In
routes.sw the controller's row is already `{Parcels, Courier, Log, Throw
ApiError}` and the route list carries that row **[run]**. Today the
fakes handle `Parcels` and `Courier`; later `Parcels.inSql` and
`Courier.overHttp` do (host-abilities.md §5.2), outside the controller,
in `main`. The quote endpoint, with a smaller row, sits in the same list.
The only edits to layered.sw that this paper asks for are the library's
names (`Status`, `headers.get`) and, if style 3 is taken, `show` taking a
`ParcelId`.

**`Net`, concretely.** host-abilities.md §5.1 has `connect`, `send`,
`receive`, `listen`, `accept`, with `receive` and `accept` waiting. For
the first milestone only `listen`, `accept`, `receive`, `send` and `close`
are needed. I'd add to that design now, so stage two doesn't reshape it:

```
ability Net where
  …
  receive: (Socket, Duration) → {Net} Result Net.Received Text     -- Received: Arrived bytes | Closed | TimedOut
  send: (Socket, List Bytes) → {Net} Result () Text
  await: (List Socket, List Listener, Duration) → {Net} Net.Ready  -- stage two: which has bytes or a caller, or time ran out
```

`await` is the one operation that waits in a server with many
connections. It is concurrency.md §7.3's `IO.next` seen from sockets
only, so if that design is adopted `await` becomes a wrapper over it,
and if it isn't, `await` still serves the computing service.

## 11. Stages

Agent hours, **[guess]**, scaled to how lanes have run. Stages 1 to 4 are
the first milestone; 5 to 7 follow it in order; the proofs run beside.

| # | Stage | Ends in | Size | Stop if |
|---|---|---|---|---|
| 1 | **`Bytes`** (§1): `Byte`, the type, the functions as definitions, natives with their hash pins, UTF-8 both ways with the law, `IO.readBytes` kept as it is | reader.sw ported to `Bytes` and re-measured | 6 to 10 | the ported head reader isn't under 100 instructions a byte: then profile before building on it (a class table, `span` as a native) |
| 2 | **HTTP in memory**: `Method`, `Status`, `Headers`, `Request`, `Response`, the reader and printer of §2 with §2.3's tests, `Path`, `Route`, `Routes`, `Http.Test` with `overBytes`. Needs `Std.Json` (microservices.md layer 4, 8 to 12, not counted) for `Http.ok` and `request.json` | the first page's quote service and layered.sw passing tests through `Http.Test.overBytes`, in the playground too | 6 to 9 | a 1 MB JSON body takes over 20 ms to read with the real `Std.Json` on `Bytes`: then JSON reading gets its own performance lane before stage 3 is advertised as usable |
| 3 | **Serving, one connection at a time.** Needs `IO.host` and handles with the listening half of `Net` (host-abilities.md stages 1 and 3, 11 to 18, not counted; no `connect`). `Http.serve`: accept, read with deadlines, `Expect`, respond, close | the `curl` lines of §0 | 3 to 5 | a small request costs over 50 µs of our own time (host-abilities.md's test): bind a host HTTP library behind one operation instead |
| 4 | **Many connections**: `Net.await`, the connection table, keep-alive, pipelining, the time limits of §3.2, the scripted-connection tests | 1,000 idle connections held while `curl` is answered at once; a slow-client test | 4 to 6 | the loop's own cost per request passes about 10 µs, or `await` can't be given the same shape on the playground's runner (it can refuse it, as `net.connect` is refused) |
| P | **Proofs** (§2.5): (a) and (c) with stage 2; (b) after it | three theorems | 3 to 5; (b) 8 to 15 | (b): two lanes without the header loop's lemma closing: stop, keep (a) and (c), and write up what the loop needs |
| 5 | **The HTTP client**: `connect`, outgoing TLS as a host flag, the reader in the response direction, `Http.Client` and `Courier.overHttp` | layered.sw's courier called over HTTP on loopback | 5 to 8 | the reader needs more than a new first-line function and the close-ends-body rule to read responses: then §10's sharing claim was wrong and the reader is split deliberately |
| 6 | **Postgres over `Net`** (host-abilities.md stage 5) | the parcels in a database | 10 to 15 | as there |
| 7 | **Handlers that wait** (concurrency.md's stages, once decided) | a slow courier doesn't hold other requests | as there | as there |

**Stage 1 as built (SW-7669, 23 Dec 2026).** `Bytes` is
`std/Bytes/Bytes.sw` with its law in `std/Bytes/Utf8.sw`; the port is
[http/reader-bytes.sw](http/reader-bytes.sw), with the same 20 tests.
Measured once, `build --native --optimize`, instructions retired, less
the start-up **[run]**:

| | reader.sw (lists) | reader-bytes.sw |
|---|---|---|
| the 507-byte GET's head, by hand | 136,000 (269 a byte) | 350,000 (690 a byte) |
| finding the head's end | 18,400 (36 a byte) | 4,100 (8 a byte) |
| reading a 1 MB chunked POST | 587 million, 76 MB peak | 102 million, 10 MB peak |

So the stop rule fires: the head reader is not under 100 instructions a
byte, and is slower than the list version. The whole-buffer natives
(`find`, `concat`, pieces) do what §1 hoped; the head doesn't, because
`Bytes.span` is a loop of one `Bytes.get` a byte, and a call of a native
from compiled code costs about 460 instructions whatever it does (a loop
of `Text.slice` costs 454 a turn, of `Bytes.slice` 464, of `Bytes.get`
473, against 99 for `Array.get`; why the array's is cheaper wasn't
looked into).
Before stage 2 builds on it: `span` and a byte class as natives, or
`Bytes.get` and `length` read by compiled code itself, or a cheaper call of natives in general (finding 4 of §13).

What the build order removes from the milestone: stages 5 and 6, `connect`,
sign-in hashing for Postgres, and the `Sql` and `Http.Client` abilities:
about 20 to 30 hours, moved, not dropped. What it adds to this paper's
part: stage 4 is now before any database, because a service that only
computes is still held by a slow client.

## 12. Questions that are Matt's

**1. Routes as values with typed holes as the standard way (§5.3)?**
[rec: yes]. Example: `Route.on Get (Path.root |> .at "parcels" |> .hole
parcelId) (id request => …)` against `| (Get, ["parcels", id]) => …`. The
first gives typed handlers, 405s and a printable list, and costs a `Path`
type to learn; the second stays legal either way. If yes, stage 2 builds
`Path` and `Routes` and the guide teaches them; if no, stage 2 is two
hours smaller, the guide teaches `match`, and 405 is each service's job.

**2. Refuse what could be read two ways, even where the RFC allows it
(§2.3)?** [rec: yes]. Example: a request ending its lines with a bare
line feed gets 400 from us and is accepted by hyper's parser and, it
seems, Go. An old or hand-written client may be refused. If yes, the
reader's grammar and proof (b) are the strict ones; if no, each
tolerance is a row to decide and (b)'s statement grows a normalising
step.

**3. Add "which socket is ready" to `Net` now, so the first real server
holds many connections on one thread before any concurrency model is
chosen (§3.3, §10)?** [rec: yes]. Example: with it, 1,000 idle browsers
cost 1,000 table entries; without it, the server closes after every
answer and ten slow clients hold it for 100 s. If yes, host-abilities.md's
`Net` gains `await` and deadlines when its stage 3 is built, and stage 4
here follows stage 3; if no, the milestone stops at stage 3 and waits for
the concurrency decision.

**4. Prove the reader, or only test it (§2.5)?** [rec: prove (a) and (c)
with the code; (b), read-back, as a separate stage with its stop rule].
Example: (c) is "no handler can split a response", true by a type. If
yes to (b) too, stage P's 8 to 15 hours are scheduled after stage 2 and
the reader is written with the proof in mind (first-order loops, the
printer beside it); if no, they aren't, and the three statements stay as
tests.

## 13. Findings worth tickets

1. `IO.readBytes` gives `List Nat`; a 1 MB input held as lists took 74 MB
   **[run]**. `Bytes` (stage 1) is the fix; the operation should return
   it afterwards.
2. `Parse.run` can't tell "the input ended" from "the input is wrong",
   and can't be resumed **[read]**. A flag on `Parse.Failure` (the
   furthest point is the end of input) would let any `Parse` grammar be
   used on a stream by retrying.
3. Number literals can't be patterns for a refined number type such as
   `Byte`; byte-level code matches `[13, 10, ..rest]` naturally **[run,
   on `Nat`]**. Wanted with stage 1.
4. Byte classification is a chain of comparisons (`isTokenByte`: twelve
   ranges); a constant lookup table (an `Array Bool` of 256, or a native
   `Byte.inClass`) is the obvious speed-up and a general need for
   lexers. Measure in stage 1.
5. `L-SHADOW` fired 10 times in reader.sw **[run]**: threading "the rest
   of the input" through nested matches re-binds `rest` at each step, and
   distinct names (`rest1`, `afterName`) read worse. Either parsers are a
   case for the hint to allow, or the idiom wants a `let … else` chain;
   `L-LET-ELSE` fired 4 times on the same code.
6. Text pieces of the samples' requests are written with `\r\n` escapes
   by hand; a test helper `Http.Test.request ["GET / HTTP/1.1", "Host:
   a"]` joining with CRLF belongs in stage 2.
7. JSON reading speed (419 instructions a byte by hand over lists) needs
   a benchmark of its own once `Std.Json` exists; it is the computing
   service's main cost for large bodies.
8. host-abilities.md §5.1's `Net` should be amended when its stage 3 is
   briefed: `receive` with a deadline and a three-way answer, `send`
   taking pieces, and (question 3) `await`.

The samples keep 24 lint hints between them (19 in reader.sw, 5 in
routes.sw, one of those in layered.sw's own lines) **[run]**; they are
experiments and I left them.

## 14. What I couldn't verify

- Every **[web]** fact came through a tool that summarises pages; quoted
  RFC wording should be checked against the RFC before it is copied into
  code comments or docs.
- Not re-read today, so **[guess]** where used: RFC 9112 §3.2.2 (servers
  must accept an absolute-form target), RFC 9110 §5.5 (which bytes a
  header value may hold), RFC 3629's exact rules, and that nginx reads a
  whole request before passing it upstream.
- Not found on the pages read: hyper's handling of both lengths; whether
  Go accepts a bare LF (its line reader suggests so); warp's default
  header limit; servant's OpenAPI derivation; mist's HTTP/2 support;
  Dream's `:param` and test helpers (its docs have moved); whether Lean
  has a public HTTP client.
- Times were taken once on a machine at load 6; instruction counts are
  steadier. The split of the 74 MB between the request's list and the
  text it was built from wasn't measured.
- Nothing about `Bytes` was run: its speed-up over lists, in-place append
  and the natives' pinning are by analogy with `Text` and `Array`.
- The reader as a resumable state machine (§2.1), `Net.await`, the
  connection table, query parameters as holes, `Http.Test.overBytes` and
  the scripted connection are designs; none was prototyped. The
  experiment's reader restarts from the front.
- No proof was attempted. `NeverPastTheLimit` passes on fifteen instances
  and `ReadsBack` on two; (b)'s size is a guess from the shape of the
  loops.
- The experiment's JSON reader has no escapes and whole numbers only; a
  real one will be slower per byte on text-heavy bodies.
- The sibling paper (SW-7653) didn't exist in my worktree; §4.5 is what I
  expect it to need, not something agreed with it.
