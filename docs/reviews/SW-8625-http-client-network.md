# Review of SW-8625: the HTTP client as it reaches the network

26 December 2026. Read at b2ed0b0ece on lane/SW-8625; compiler ver-batch73 with the worktree's std.
Probes are in `p/` beside this file, sources read in `web/`. Every finding was run unless it says "not run".
Paths are under crates/elab/src/std/Http.

Verdict: no way found to put a second request on the wire, change the framing, reach another host, or read a
wrong body. Two things should be mended before it is used on real APIs (findings 1 and 2), and 3 before chunk
extensions meet a real proxy. The rest is small.

## Findings, by harm

### 1. A next-page link with `+` in its query asks for something else, silently (p/pages.sw)
A page says `link: <http://a.example/v2/items?q=foo+bar&page=2>; rel="next"`. `Client.linkedPages` then sends
    GET /v2/items?q=foo%2Bbar&page=2
Servers that read a query as a form take `+` as a space and `%2B` as a plus (WHATWG URL standard, urlencoded
parser: "Replace any 0x2B (+) in name and value with 0x20 (SP)"). So page 2 is of another search, and the
result is an `Ok` list mixing both. `?raw` also becomes `?raw=`, and `a:b/c,d` is escaped, which a signed or
opaque link may not survive.
Place: Client.sw `Http.Origin.follow` (135-144) decodes, `Http.Link.encode` writes again; `Http.Target.read`
gives `+` and `%2B` the same value, so the difference is already lost there.
Mend: keep the link's own target text, checked by `follow` as now, and put that on the request line.
Older than this lane (SW-8608), but this lane makes it reach servers.

### 2. A next-page link that ends in a slash stops the listing (p/pages.sw)
`</v2/items/?page=2>; rel="next"` gives `Broken`: "not sent: the path has an empty segment" after page 1.
Same root and same mend as 1; see question 5. Also: `Path.from "items/"` compiles and sends `GET /items%2F`
(p/plus.sw), so an API whose addresses end in a slash can't be called, and the author isn't told.

### 3. Chunk extensions are refused, which RFC 9112 forbids (p/reader.sw)
`2;x=y\r\nhi\r\n0\r\n\r\n` is refused. §7.1.1: "A recipient MUST ignore unrecognized chunk extensions."
Place: Wire.sw `Http.Wire.chunks`. Mend: see question 5.

### 4. An answer sent before the whole request was taken is lost (p/over.sw, p/srv.py, over loopback)
A server that refuses a 5 MB body from the head alone with a 413:
    closes at once:           no answer: the connection was lost, in 209 ms
    leaves the connection:    no answer: the other side didn't take the request in time, in 3003 ms
    curl, the second server:  413
RFC 9112 §9.5: a client sending a body "SHOULD monitor the network connection for an error response while it is
transmitting". The caller gets `NoAnswer` ("may have acted") for a plain refusal, and waits out the limit.
Place: OverNet.sw 133-134. Mend: after a failed send, receive what has already arrived and use it if it is a
whole answer; for the second case the send must also look for bytes while it waits, which needs `Net`.

### 5. A method made by hand can forge a log line (p/wire.sw)
`Http.Method.Other "GET\n200 forged line"` is not sent, but the problem prints as two lines:
    Err (GET
    200 forged line http://a.example/v2/items: not sent: the method isn't a method's name)
Place: Client.sw `Http.Call.line` (183), the one part it writes unescaped. Only a program that takes a method
from outside is open to it; our own server admits only tokens. Mend: write the method through
`Http.Link.encode`, or `***` when it isn't a token.

### 6. Printing a Call or a Request shows secrets that `describe` hides (p/wire.sw)
`"${call}"` prints `query = [("api_key", "S3CRETQ")]`, `x-api-key: S3CRETH` and the body's bytes. The bearer
token prints as `***`. Nothing in the docs says the query is safe there, but `Call.line` hides it with care.
Mend: `Show` for `Http.Call` as `Http.Call.line`; consider `x-api-key` and its like in `Http.Header.signsIn`.
A token in the PATH (some APIs do that) is printed by `line` and `describe` too; the docs promise only headers
and queries, and could say so plainly.

### 7. Sent requests carry no `user-agent`
RFC 9110 §10.1.5: a user agent SHOULD send one "in each request unless specifically configured not to". Typed
calls have no way to add one short of `.request`. Some public APIs refuse a request without it (not run).
Mend: a default one, replaced by the call's own.

### 8. Two `content-type` headers (p/dup.sw)
`Http.Request.to` with a `.body` hole and then `.withHeader "content-type" "application/vnd.x+json"` sends both.
Our own server refuses that (`Http.Wire.once`). Mend: a way to replace a header, used in that example of use.

### 9. Memory for one-byte chunks (p/cost.sw)
A 1 MB body in 1,000,000 one-byte chunks (6 MB on the wire): 492 MB resident against 270 MB for an empty run,
so about 220 bytes for each byte of body. Bounded by `mostBody`: some 230 MB at the default, more if it is
raised. Mend: join `done` when it holds many pieces, as `manyPieces` does for `pieces`.

## Question 4: NotSent, the deadline, the socket
- NotSent is given only before `Net.send` is called (a fault, a failed connect, no time left). Every send error
  is NoAnswer, even where nothing went: the safe side.
- Deadline: a server dripping a byte every 50 ms was cut off at 3001 ms of 3000; a stalled send at 3003.
- The socket is closed after every outcome of a made connection: `exchange` has only Net and Clock in its row, so
  no Fail or Throw can leave it, and the program's own handlers are inside `overNet`, which resumes them only
  after the close. The one exception, by reading: a hand-written Net or Clock handler outside that never resumes.

## Question 5: ordinary answers it refuses

Sources: RFC 9110 and 9112 (rfc-editor.org); Go master net/http response.go, transfer.go, internal/chunked.go,
transport.go, net/textproto/reader.go; curl master lib/http.c, http.h, http_chunks.c; hyper master
proto/h1/role.rs, decode.rs; httparse master lib.rs. All fetched today and read, not run.

| Answer | RFC | Go, curl, hyper | Recommend | Cost in safety |
|---|---|---|---|---|
| `HTTP/1.1 200` with no space after the code | 9112 §4: a server MUST send the space; a recipient MAY parse on whitespace, and is warned about response splitting | all accept: Go cuts at a space if there is one; curl "browsers do not so let's not insist"; httparse "we'll just handle any response that doesn't include a reason-phrase" | accept exactly `200` then CRLF, nothing looser | none seen: the line still ends at CRLF and the framing isn't touched |
| Chunk extensions | 9112 §7.1.1: MUST ignore | all accept; Go counts excess bytes (16 KiB), hyper stops at 16 KiB a body | accept | keep it to `;` and then no CR, LF or control byte before the CRLF, and a total limit; `chunks` looks at 10 bytes for the line end and `ResponseReader.most` counts 13 a byte, so both change, or the fuel runs out |
| Trailers | 9112 §7.1.2: MAY retain or discard; MUST NOT merge into the headers by default | Go gives them apart, hyper apart (16 KiB limit), curl passes them on as trailer headers | accept and discard | none if they are read by the header-line rules, count against a limit and never join `headers`; the fuel again |
| Header values that aren't UTF-8 | 9110 §5.5: SHOULD treat obs-text as opaque data | all accept bytes 0x80-0xFF | accept, value decoded with U+FFFD; still refuse if the header is content-length, transfer-encoding or content-encoding | small: the text isn't the bytes sent, so two different values can look equal. The same for U+0080-9F, U+2028 and U+2029, refused now |
| Over 100 header lines | 9110 §5.4: no predefined limit; a client MAY drop lines only where that is safe | hyper 100 by default; curl 5,000 lines and 300 KiB; Go no line count, 10 MiB | keep refusing | hyper has the same limit, and the 32 KiB limit usually comes first |

Others found, keep refusing unless a real server shows up: `2 ` with blanks after a chunk size (Go trims them);
`transfer-encoding: identity`; an empty `content-encoding:`; `gzip` on an empty chunked body; a bare LF as line
end (9112 §2.2 MAY); a 1xx with `content-length: 0`; a 204 or 304 with contradictory lengths.

**An empty path segment.** The danger `Http.Call.fault` names is a hole left empty, `["repos", ""]`. For typed
calls `Http.Request.to` already stops that as `Unaddressed`. So: keep refusing an empty segment in a call made
by hand, and let a slash at the end be said on purpose: by `follow`, which read it from the server's link
(finding 1's mend covers it), and by a path that says so. Same origin either way, so nothing new is reachable.

**A line end in a query's value.** Safe to send: it goes as `%0A`, inside the request line, and no byte below 32
reaches the wire (p/wire.sw shows `%0D%0A` for an origin's `under`, which isn't checked and is harmless). A
Stitchwort server answers such a request 400, which is a truer result than NotSent. Drop the check for the query;
the path's could go for the same reason.

## Question 6: the docs against the code
- OverNet.sw 52: "A typed call never has any of these, but for a line end in a query's value". Not so: a text hole
  in the path with a line end or a tab is NotSent too (`typed nl`, `typed tab` in p/pages.sw), and so is any
  typed call to an https origin.
- ResponseReader.sw 213: "the work is in proportion to the bytes, however they are cut". Not in the head, where
  all of an unfinished line is joined at every piece; nor for long bodies, joined every 1,024 pieces. No harm
  measured: a 32,000-byte line in single bytes and 4 MB in single bytes took 0.46 s and 1.17 s with start-up.
- ResponseReader.sw's "Refused besides" leaves out: an HTTP/1.0 answer with Transfer-Encoding, U+0080-9F, U+2028
  and U+2029 in a header, `content_length` with an underscore, over 100 lines, and an interim answer with a length.
- Guide, chapter 12: "It is sent once, whatever happens" needs "unless `signedIn` renews its token".
- `http-client.md` §7.3's table still says a body with no length is refused; the note in §9 corrects it.
- The others I compared held: 2 s of connecting, 1 MiB, accept-encoding, `connection: close`, 32 KiB on 100 lines.

## Tried, and it held
- Wire: CR, LF, NUL in a header's name or value make no header; own host, content-length, transfer-encoding and
  connection headers are dropped; a body that is itself a request goes with its length; a hand-built Origin with
  a line end or `a/../b` in `under` is percent-encoded. `..%2F..%2Fadmin` can be sent as one segment, token
  included: same host, and it matters only to a server that decodes `%2F` before routing.
- Other hosts: `http://a.example\@evil.example`, `a.example.`, `evil.example` and `?page=2` as next links are all
  refused; a link in capitals with `:80` is rightly followed.
- Tokens: https origin, nothing connects; the same host as http on port 443, no token sent.
- No text of the server's in any Problem, with a secret put in the status line, header names, lengths, encodings,
  cookies, bodies and JSON keys. A link header that doesn't read shows the one character it stopped at.
- Reader against a separate RFC 9112 reader in Python (p/gen.py, p/cmp.py): 9,000 answers, mutated, seeds 1-3. No
  answer read differently; every disagreement was a refusal. Each was also cut at every place and into single
  bytes, under two sets of limits and for HEAD: the same result each time.
- Fuel: a head of exactly 32,768 bytes and 300 one-byte chunks with 8-digit sizes, a byte at a time: read whole,
  36,680 pieces of 36,732 allowed. By the arithmetic the margin is always 52 for this shape.

## Not done
No https (there is none), no real DNS failure, no `--js`, no concurrent calls, no signal during a call.
