# A running service, attacked from outside (SW-7777)

**What was run.** `docs/guide/examples/quotes.sw` (from `lane/SW-7745`,
with only its port changed), built as an executable by the compiler of
`ver-batch9` with main's std at c0c502141a, listening on 127.0.0.1 on a
free port. Two copies: one attacked, one for the steady run. Everything was
sent from Python on the same Mac (Darwin 27.3.0), which was busy, so times
of a second or less are rough. nginx 1.30.8 (from nixpkgs) answered the
same bytes for comparison. Nothing was fixed. No cargo builds.

**In one paragraph.** The reader is strict and nothing got past it: of 98
hand-made requests and 600 generated ones (seed 7777), none was read two
ways, none left the connection open, none stopped the next caller being
answered, and the service never died or printed anything. It is stricter
than nginx nearly everywhere. The findings are about time, not parsing:
**one request can hold the service for two minutes** (finding 1), and
connections that say nothing hold it for 30 s each, in a queue (finding 2).
Twenty minutes of ordinary use leaked nothing.

Replayable bytes are in [service-from-outside/cases/](service-from-outside/cases/)
(those under 4 KB; `part1.py` writes all 98), sent with
`nc 127.0.0.1 PORT < case.bin`. The scripts beside them are the ones run.

## Findings

### 1. High: a number of a million digits holds the service for 113 s

`POST /quotes` with `{"postcode":"EH1","grams":999…9}`, the number a
million digits long: a body of 1,000,027 bytes, under the 1 MiB limit.
The answer (400, "expected a whole number from 0 to 9007199254740991") came
after **113 s**, and nobody else was served meanwhile. The cost grows
faster than the length:

| Digits | 5,000 | 25,000 | 50,000 | 100,000 | 200,000 | 1,000,000 |
|---|---|---|---|---|---|---|
| Seconds | 0.01 | 0.05 | 0.21 | 0.67 | 3.0 | 113 |

The request's time limit doesn't apply: it covers the request arriving
(`Http.Serve.converse`), not answering it. A caller repeating this keeps
the service down with 9 KB a second.

*Should:* refused in time proportional to its length. *Cause:*
`Json.Reader.digits` (`std/Json/Read.sw:96-99`) builds the number as
`value * 10 + digit`, one big multiplication for each digit, and nothing
limits a number's length; the range check comes after. A limit on digits
(a few hundred would hold any sensible number; the exponent is already
handled without building the number: `1e999999999` answers at once) or
refusing in the codec before conversion. *Case:*
`cases/78-json-number-5000-digits.bin` is the shape;
`part1.py` and the script in §"Sizes" make the long ones (too big to keep).

I know runaway computation was set aside for now. This is here because a
stranger needs one request, inside every stated limit, and because it is a
parser's cost and not a handler's.

### 2. High, and known in kind: silent connections queue, 30 s each

One at a time is known; this is its size. A connection that says nothing
is given the whole `requestTime`:

| What the stranger does | An honest caller behind it waits |
|---|---|
| half a request, then silence | 30.7 s (the stranger gets a 408) |
| a byte a second | 30.7 s: the limit is on the whole request, so trickling buys nothing extra |
| a whole request, never reads the answer, never closes | 0.9 s (the 1 s drain) |
| the same, and keeps sending | 1.0 s |
| resets part-way | nothing |
| 50 connections reset before they are accepted | nothing (the fix from SW-7754 holds) |
| 3 silent connections ahead | 89.8 s: three times 30 |
| 500 opened and left | 135 connected and the other 365 could not; an honest caller could not connect at all; the service held 1 more open file |

So the hold is 30 s for each silent connection ahead, and the system's
queue takes about 128 of them: **over an hour for the price of 135 idle
sockets**, refilled for nothing. When the 500 hung up, the next caller was
answered at once. Nothing here is worse than the stated limits for one
connection (30 s to arrive, 10 s to send, 1 s to drain); the finding is
that they multiply. A connection that has sent *nothing* could be given
far less than one that has started (nginx's default for a silent client is
60 s, but it serves others meanwhile). The real cure is
[concurrency-one-page.md](../proposals/concurrency-one-page.md) §5.
*Cause:* `Http.Serve.connection` (`std/Http/Serve.sw:137-144`) sets one
deadline for idle and started connections alike.

### 3. Medium-low: a megabyte of ordinary JSON takes about a second

| Body, about 1 MB | Seconds |
|---|---|
| one long string | 0.6 to 1.0 |
| 80,000 keys | 1.7 |
| an array of 500,000 zeros | 1.5 |
| 100,000 small nested arrays | 1.7 |
| a megabyte of spaces, then a small object | 0.2 |

Linear, so not finding 1, but a stranger sending a megabyte a second has
the whole service. The attacked copy's resident memory went from 4 MB to
198 MB during these and was 146 MB afterwards; I did not find which body
cost most. A smaller default body limit for a JSON service would cut both
(1 MiB of JSON is a great deal for a quote). *Cause:* the reader works on a
list of characters (`std/Json/Read.sw`).

### 4. Low: `HEAD` is refused

`HEAD /zones/2` answers 405 with `allow: GET`. RFC 9110 §9.1: "All
general-purpose servers MUST support the methods GET and HEAD." Health
checks and `curl -I` use it. nginx: 200. *Cause:* the routes match `Head`
as its own method (`std/Http/Http.sw:37`); nothing answers it from a `Get`
route. *Case:* `cases/39-head.bin`.

### 5. Low: three places stricter than the RFC allows

All safe for smuggling; each could surprise an honest client or a proxy in
front.

| Case | Ours | nginx | RFC 9112 |
|---|---|---|---|
| a chunk extension, `23;a=b` (`11-chunked-ext`) | 400 | 200 | §7.1.1: "A recipient MUST ignore unrecognized chunk extensions" |
| an empty line before the request line (`33-leading-crlf`) | 400 | 200 | §2.2: a server "SHOULD ignore at least one empty line (CRLF) received prior to the request-line" |
| `Expect: 100-continue` (`69-expect-continue`) | 417 | 100 | RFC 9110 §10.1.1 asks for a final status or a 100, and keeps 417 for an expectation *other* than 100-continue; curl 8.14 added the header only for my 1.1 MB body, which got 417 where 413 was the truth |

*Cause:* `Http.Wire.chunks` (`std/Http/Wire.sw:284-295`) wants the line end
straight after the hexadecimal digits; `Http.Wire.head` (`Wire.sw:220`).

### 6. Low: no `Date` header

RFC 9110 §6.6.1: an origin server with a clock "MUST generate a Date
header field" in 2xx, 3xx and 4xx responses. Ours send `content-type`,
`content-length`, `connection` and nothing else.

### 7. Low, for services on a desk: any `Host` is served, and any `Content-Type`

`Host: evil.example` gets a 200, and a POST with `Content-Type: text/xml`
is read as JSON (`93-content-type-xml`). Together these are what a web
page needs to reach a service on 127.0.0.1 from a browser (DNS rebinding;
a form or `fetch` with a simple content type needs no preflight). Nothing
to steal from `quotes`; a service with effects would care. Worth a line in
the guide, and perhaps a setting for the hosts answered to.

### 8. Low: text that changes direction passes

Control characters are refused everywhere I tried: raw in the request
line, escaped in the target (`%1b`, `%0d%0a`, `%7F`, C1 controls as
`%C2%9B`, U+2028), in a header's value, and raw in a JSON string. U+202E
(right-to-left override) is not: `/zones/%E2%80%AEX` is a segment (404
here), and a JSON string holding it is echoed in the 400's message. In a
log line or a terminal it reverses what follows. *Cause:* the test for
"control or line-breaking" in `Http.Target.decoded` (`std/Http/Http.sw`,
used at 430-440) doesn't count the direction marks (U+202A to U+202E,
U+2066 to U+2069).

### 9. Low: one address, two spellings

`GET /zones/02` answers as `/zones/2` (found by the generator). The
target's doc promises "a path has one spelling" and refuses `%61` for `a`
on that ground; a number with leading zeros is the same kind of second
spelling. *Cause:* `Hole.nat` (`std/Http/Routes.sw`).

## What it tells a stranger

Nothing it shouldn't. No `Server` header, no version, no paths, no stack.
A 400 says which rule the request broke, in a fixed sentence, and three of
them give limits (8,192, 32,768, 1,048,576 bytes), which are in the docs.
A body error quotes the client's own value back, JSON-escaped and cut
short (a 5,000-digit number came back in a 240-byte response), under
`application/json`, so a browser won't run it. I could not get a 500 from
`quotes`: its handlers have no failure nobody meant. By reading, a 500's
body is the fixed `{"code":"internal","message":"something went wrong"}`
(`std/Http/Http.sw:337-341`) and its reason goes to the service's own
output with the method and path (`Serve.sw:120`), both of which have
passed the tests above, so finding 8 is the only thing a stranger could
put in that line. The service printed one line in the whole attack:
`listening on 127.0.0.1:60445`.

## Malformed input: the table

Every one of these closed the connection after its answer, and the next
caller was answered in under 20 ms. "—" is no answer: the server waited
for the rest, and closed when I hung up.

| Shape | Answer | RFC 9112 |
|---|---|---|
| two `Content-Length`s that differ | 400 | §6.3 rule 5: unrecoverable, 400 and close |
| two the same; `35, 35` | 200; 400 | §6.3 rule 5 allows either (nginx: 400 for the first) |
| `Content-Length` with `Transfer-Encoding` | 400 | §6.3 rule 3: may reject, must close |
| chunked, plain; `ChUnKeD` | 200 | §7.1 |
| chunk size `0x23`, `+23`, `23 `, bare LF | 400 | §7.1 (nginx takes `23 `) |
| chunk size of 24 hex digits | 413 | |
| `chunked, chunked`; `gzip, chunked` | 501 | §6.1: 501 for a coding not understood |
| `identity` or `xchunked` with a length | 400 | §6.3 rule 3 |
| chunked in HTTP/1.0 | 400 | §6.1: treat as faulty |
| bare LF line ends | 400 | §2.2: may accept; refusing is allowed (nginx: 200) |
| bare CR in a value; NUL in a value, a name, the target | 400 | §2.2; RFC 9110 §5.5 |
| a space before the colon | 400 | §5.1: "MUST reject … with a response status code of 400" |
| a folded header; a space before the first header | 400 | §5.2; §2.2 |
| no `Host`; two | 400 | §3.2: MUST 400 |
| HTTP/0.9; `HTTP/2.0`; `http/1.1` | —; 505; 400 | §2.3 |
| two spaces or tabs in the request line | 400 | §3: may accept; refusing is allowed |
| absolute form naming another host; `*`; `CONNECT` | 400; 400; 501 | §3.2 |
| a 100 KB target; 100 KB header; 5,000 headers; 2 MB with no end | 414; 431; 431; 431 | §3: 414; the rest RFC 6585 §5 |
| 2 MB with no space or line end | 501 "the method is over 8192 bytes" | §3: 501 for a method too long |
| wrong UTF-8 in the target, raw or escaped; `%2`; `..` | 400 | |
| a fragment (`?a=b#c`) | 400 | RFC 9110 §7.1: no fragment in a target |
| `Content-Length` negative, `+35`, hex, 26 digits, `3 5` | 400 | §6.3 rule 5: an invalid length is unrecoverable |
| a 10 MB body claimed | 413, before any of it is read | |
| a second request after the body | ignored, connection closed | §9.3: `connection: close` was sent |
| body: wrong UTF-8; a raw NUL; BOM; trailing bytes | 400 | RFC 8259 §8.1, §7 |
| JSON 100,000 deep, arrays or objects | 400 "nested too deeply", in 10 to 40 ms | RFC 8259 §9 allows a limit |
| a repeated key, either order | 400 | RFC 8259 §4: names "SHOULD be unique"; refusing avoids the two-readers trap |
| `1e400`; 2^53 + 1; `"1000"`; `01000` | 400 | |
| `1e3`; `1000.0`; `-0` | 200; 200; 422 | whole numbers however written |
| a lone surrogate; a pair | 400; 200 | RFC 8259 §8.2 |
| an unknown field | ignored, 200 | |

Generated: 600 mutations of three good requests (bytes changed, inserted,
deleted, lines doubled and swapped): 446 were 400, 61 were 200, 55 got no
answer (cut short; closed when I hung up), the rest 404, 405, 422, 501,
505. All 61 of the 200s were the same request in other letters'
case, a doubled identical `Content-Length`, a changed `Accept`, or finding
9. None left a connection open or held the next caller.

## Steady use

Twenty minutes of ordinary requests, one after another as fast as they
were answered (a mix of good and refused, seed 7777), against the second
copy:

| Minute | Requests so far | Resident memory, KB | Open files | Failed |
|---|---|---|---|---|
| 0 | 0 | 4208 | 10 | 0 |
| 1 | 32168 | 23088 | 10 | 0 |
| 2 | 51624 | 5824 | 10 | 0 |
| 3 | 70613 | 5824 | 10 | 0 |
| 4 | 89612 | 5824 | 10 | 0 |
| 5 | 105589 | 5824 | 10 | 0 |
| 6 | 124501 | 5824 | 10 | 0 |
| 7 | 141883 | 5824 | 10 | 0 |
| 8 | 162492 | 5536 | 10 | 0 |
| 9 | 182709 | 5536 | 10 | 0 |
| 10 | 204433 | 5536 | 10 | 0 |
| 11 | 227583 | 5536 | 10 | 0 |
| 12 | 246334 | 5536 | 10 | 0 |
| 13 | 260461 | 5536 | 10 | 0 |
| 14 | 275176 | 5536 | 10 | 0 |
| 15 | 291032 | 5536 | 10 | 0 |
| 16 | 307442 | 5504 | 10 | 0 |
| 17 | 326018 | 5536 | 10 | 0 |
| 18 | 347633 | 5536 | 10 | 0 |
| 19 | 370438 | 5536 | 10 | 0 |
| 20 | 392964 | 5536 | 10 | 0 |

392,964 requests, none failed. Memory is flat at 5.5 MB from minute 2 (it started at 4.2 MB; the one reading of 23 MB at minute 1 was gone by the next and never came back, and I don't know what it was). Open files stayed at 10. No leak.

## Not done

No 500 was produced (finding 8 and the log line rest on reading). No
caller that stops reading a *large* answer: `quotes` has no answer over a
few hundred bytes, so `sendTime` was never reached. Caddy wasn't run;
nginx's `return 200` doesn't read bodies, so the comparison is of heads.
Nothing was run on Linux. The memory in finding 3 is the high-water mark
after a batch, not measured body by body.
