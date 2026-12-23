# SW-7734: a hostile review of the HTTP/1.1 reader and the response printer

23 Dec 2026. Reviewed: `crates/elab/src/std/Http/Wire.sw` (reader, printer),
`Http/Http.sw` (values), `Http/Routes.sw` (routing) and `Bytes/`, against
`docs/proposals/http.md` §§2 and 3.1 and D4179 (strict: every ambiguity
about where a message ends is refused). No library code was changed.

Everything marked **[run]** was run with the batch-5 compiler against this
branch's library; the programs, inputs and outputs are in
[SW-7734-probes/](SW-7734-probes/) (how to run them is at the end).
**[read]** is from reading the code. Protocol facts were checked against
the RFC text on 23 Dec 2026 and are cited by section; facts about proxies
say where they come from, and what could not be verified says so.

## Summary

**Where a message ends, the reader held.** None of the published smuggling
classes gets a request past it with two possible endings: of 232
hand-written requests (64 on the two framing headers, 32 on chunks, 61 on
line ends, blanks, methods, versions and headers, 75 on targets) every one
that plays on framing is refused, or is read the one way the grammar
allows. The two stated claims held over
41,500 generated requests cut at every byte. The printer wrote exactly one
well-framed response for each of 4,000 hostile responses, and a forged
header or status record does not compile.

**What is wrong**, by what an attacker gains:

| # | Finding | Gain | Size of fix |
|---|---|---|---|
| W1 | The reader re-reads the whole buffer on every `next`; a chunked body sent in small writes costs time that grows with the square of its size | 96 KB of request holds a core for 55 s (measured) | the reader keeps its place, as http.md §2.1 said it would |
| W2 | Absolute-form targets: the authority is cut only at `/`, and its host is dropped while `Host` is kept | `GET http://a?/admin` is the route `/admin` here and the path `/` with a query to an RFC reader; the service sees a `Host` the proxy did not route on | small |
| W3 | `Host`'s value isn't checked | `Host: a/../b @c` reaches the service as its host name | small |
| W4 | `Response.toBytes` defaults `method` to `Get` | a server loop that forgets the argument writes a body after `HEAD`, which the client reads as the next response | one signature |
| W5 | `CONNECT` is read as an ordinary method; a 205 is written with its body | a 2xx to `CONNECT` with a length is a tunnel to the client and a framed response to us | small |
| W6 | Response header names may hold characters that aren't a token's | a response some clients and proxies refuse; no injection | small |
| W7 | U+0085, U+2028 and other non-ASCII line breaks pass in targets and header values | a forged line in a log that treats them as line ends | small |
| W8 | A bare CR after the version gives 505, not 400 | none | trivial |

**What is a choice**, not a bug, but lets a request past a check made
elsewhere: one route has many spellings (`//admin`, `/admin/`, `/%61dmin`
all reach the route `admin`), and `headers.get` gives the first of a
repeated header. Both are questions for Matt (end of this note).

## 1. Request smuggling

Smuggling needs a request that two programs end at different places
(PortSwigger, "HTTP Desync Attacks: Request Smuggling Reborn", 2019,
https://portswigger.net/research/http-desync-attacks-request-smuggling-reborn;
the class pages are https://portswigger.net/web-security/request-smuggling).
For each class: the bytes, what the reader does **[run]**
(`cases.in`/`cases.out`, by label), and the rule.

| Class | Bytes (after `POST / HTTP/1.1\r\nHost: a\r\n` unless shown) | The reader | Rule |
|---|---|---|---|
| CL.TE | `Content-Length: 4\r\nTransfer-Encoding: chunked\r\n\r\n0\r\n\r\nGET /x…` (`clte`) | 400, closes | RFC 9112 §6.1: a server MAY reject, and MUST close either way |
| TE.CL | the two headers the other way round (`tecl`) | 400 | same |
| TE.TE: one side is talked out of seeing the header | `Transfer-Encoding: xchunked`; `Transfer-Encoding : chunked`; `Transfer-Encoding\t: chunked`; `Transfer-Encoding: \x0bchunked`; `…chunked\x0c`; `…chunked\x00`; `…chunked\r`; a first header line starting with a space; `X: y\r\n Transfer-Encoding: chunked`; `Transfer-Encoding:\r\n chunked`; `Transfer-Encoding\r\n: chunked`; `chunked, identity`; `identity, chunked`; `gzip, chunked`; `chunked,`; `,chunked`; `chun` U+212A `ed`; `chunked` U+00A0; `"chunked"`; `chunked;q=1`; the header twice; twice with different values; a Latin-1 byte after; an empty value (labels `te-*`) | 400 for every malformed line or repeat; 501 for every value that isn't exactly `chunked` | §5.1 (blank before the colon: MUST 400), §5.2 (folding: 400 or replace), §6.1 (unknown coding: SHOULD 501) |
| | accepted as chunked: `Transfer-Encoding: chunked`, `TRANSFER-ENCODING: CHUNKED`, `Transfer-Encoding:chunked`, `Transfer-Encoding:\tchunked`, `Transfer-Encoding: chunked \t` | read as chunked | each is the field grammar's optional blank round a value, or a name that is case-insensitive (the grammar was not re-read for this review), so a proxy has no second reading |
| `Transfer-Encoding` on HTTP/1.0 | `POST / HTTP/1.0 …` (`te-http10`) | 400 | §6.1: MUST treat the framing as faulty |
| CL.0: the back end ignores a length (https://portswigger.net/web-security/request-smuggling/browser/cl-0) | `GET / HTTP/1.1\r\nHost: a\r\nContent-Length: 5\r\n\r\nabcdeGET /x…` (`cl0-get-with-body`) | reads the 5 bytes as the GET's body; the next request starts after them | §6.3: the length is honoured whatever the method |
| 0.CL: the front end doesn't see a length the back end does (Kettle, "HTTP/1.1 must die", 2025, https://portswigger.net/research/http1-must-die) | needs a length header written so that only one side accepts it: every such spelling above and below is refused. `Expect`, which the paper also uses, is 417 | refused | |
| Two lengths | `Content-Length: 3\r\nContent-Length: 4` (`cl-two-differ`); `3` then `03` (`cl-two-03`) | 400 | §6.3 rule 5: unrecoverable, 400 and close |
| | `Content-Length: 3` twice (`cl-two-same`) | accepted as 3 | §6.3 rule 5 allows identical values |
| A list | `Content-Length: 3, 3`; `3,3`; `3, 4` | 400 | RFC 9110 §8.6: MAY reject |
| A length that isn't plain digits | `+3`, `-3`, `0x3`, `3.0`, `3e0`, `3 3`, `3;`, `"3"`, `\x0b3`, U+0663, U+FF13, empty, 20 digits, 23 digits, folded, a blank before the colon | 400 | §6.3 rule 5 |
| | `03`; nineteen digits of zeros and a 3; blanks round the value | accepted as 3 | `1*DIGIT` (RFC 9110 §8.6): leading zeros are the grammar's |
| Chunk size tricks | `3;x=y`, `3;`, `0;x` on the last chunk, `3 `, `3\t`, ` 3`, `0x3`, `+3`, `-3`, `3\x00`, U+FF13, an empty size, 9 digits, 17 digits (`10000000000000003`), `ffffffff` (labels `chunk-*`) | 400; 413 for a size over 8 digits or past the body limit | §7.1: sizes are `1*HEXDIG` and overflow must be anticipated. §7.1.1 says a recipient MUST ignore unrecognised extensions: refusing them is stricter than the RFC, on purpose (below) |
| Chunk line ends ("Funky chunks", Weikop, 2025, https://w4ke.info/2025/06/18/funky-chunks.html: TERM.EXT, EXT.TERM, TERM.SPILL, SPILL.TERM) | size line ended by `\n`, by `\r\r\n`, by `\r` alone; data followed by `\n`, by nothing, by one byte too many; a `\r\n` inside short data; last chunk `0\n\n` and `0\r\n\n` | 400 for each but the last two, which ask for more and are refused once 10 bytes are there | every variant needs either an extension to hide bytes in or a reader that takes something other than CRLF as a line end. This reader has neither |
| Trailers | `0\r\nX: y\r\n\r\n`, `0\r\nContent-Length: 9\r\n\r\n` | 400 | §7.1.2 lets them be read; refused here |
| Bare LF | request line ended by `\n`; every line ended by `\n`; one header ended by `\n`; the blank line as `\n` (`lf-*`) | 400; the last asks for more, and is 400 as soon as a `\r\n\r\n` arrives or 431 at the limit | §2.2: a recipient MAY take a lone LF. Refusing is the strict side |
| Bare CR | in the request line, in a value, at a value's end, `\r\r\n` after the request line, CR as the only line end | 400 (505 for the two request-line cases: W8); the last asks for more | §2.2: invalid, or replace with SP |
| Folding | a continuation line starting with a space or a tab, after any header or first (`fold-*`) | 400 | §5.2 |
| Odd blanks | two spaces in the request line, tabs for spaces, a leading space, a trailing space, a vertical tab, a space in the target, four words | 400 | §3: one SP each; lenient parsing "can result in request smuggling" |
| An empty line first | `\r\n` before the request line | skipped, once; two are 400 | §2.2: SHOULD ignore at least one |
| Absolute-form with another `Host` | `GET http://evil.example/admin HTTP/1.1\r\nHost: a` | accepted: path `admin`, `host` = `a` | **W2** |
| Pipelining after a refusal | a refused request followed by a good one (`serve.in`: `bad-then-good`, `good-bad-good`, `clte-then-good`) | one 400 with `connection: close`, and nothing after it; `Reader.next` keeps answering the refusal | §6.3, http.md §2.3 |
| After `Connection: close` or HTTP/1.0 | a second request behind it (`close-then-good`, `http10-then-good`) | `Http.Test.overBytes` stops. `Reader.next` itself would read the next request **[read]**: stopping is the server loop's job | see "Smaller notes" |
| `h2c` upgrade, HTTP/2 preface | `Upgrade: h2c`; `PRI * HTTP/2.0` | the upgrade is ignored and answered as HTTP/1.1; the preface is 505 | |

**What can't be closed from here.** A request with no length has no body
(§6.3 rule 7), so `POST` with neither header, followed by bytes, is two
requests (`post-nolength-body-is-next` in `serve.out`). That is right, and
it means a proxy that forwards a body while hiding its length from us
desyncs whatever we do. The one spelling I found that we read as "no
length" and a careless proxy might read as a length is the underscore:
`Content_Length: 3` and `Transfer_Encoding: chunked` are accepted as
headers of no meaning (`cl-underscore`, `te-underscore`). nginx drops such
names by default (`underscores_in_headers off`, `ignore_invalid_headers
on`: https://nginx.org/en/docs/http/ngx_http_core_module.html), so it
agrees with us; I found no named proxy that maps `_` to `-` for framing.
Hardening, cheap: refuse a header whose name is a framing name once `_` is
read as `-`.

**Refusing chunk extensions** breaks RFC 9112 §7.1.1 ("MUST ignore
unrecognized chunk extensions"). I'd keep it: extensions are where the 2025
attacks hide their bytes (Go CVE-2025-22871, Kestrel CVE-2025-55315 and
others listed in the article), and no common client sends them. It is a
choice a service author could meet only with an unusual client.

## 2. Path and header confusion

What a request's target becomes **[run]** (`cases.out`, labels `t-*`; and
`serve.out`, labels `spelling …`, where a service echoes the path it was
given):

| Target | Segments | Could it pass a path check made elsewhere? |
|---|---|---|
| `/a%2Fb/c`, `/a%2fb` | `a/b`, `c` | No: the slash is inside a segment, never a new one. A handler that pastes a segment into a file path or an upstream address gets a slash it didn't expect (below) |
| `/a%252Fb` | `a%2Fb` | No: decoded once |
| `/a/../b/./c`, `/a/%2e%2e/b/%2E` | `a`, `..`, `b`, `.`, `c` | No route matches, so 404. Not resolved, so `/public/../admin` is not `admin`. But a text hole is given `..` |
| `/public/..%2Fadmin` | `public`, `../admin` | as above: one segment holding `../admin` |
| `//admin`, `///admin///x//`, `/admin/` | `admin`; `admin`, `x`; `admin` | **Yes.** A proxy rule on the raw path (`path_beg /admin`, or an exact `/admin`) doesn't see `//admin`; we route it to `admin`. See C1 |
| `/%61dmin`, `/%61%64%6D%69%6E` | `admin` | **Yes**, against a proxy that matches without decoding. See C1 |
| `/ADMIN`, `/%41DMIN` | `ADMIN` | No: case is kept, the route doesn't match |
| `/admin;x=1`, `/public/..;/admin` | `admin;x=1`; `public`, `..;`, `admin` | No: `;` is an ordinary character, nothing is stripped |
| `/admin%3Fx=1`, `/admin%23x` | `admin?x=1`, `admin#x` | No |
| `/admin#x` | 400 | |
| `/a\b\..\c`, `/a%5C..%5Cb` | one segment, backslashes kept | No: a backslash is never a slash |
| `/admin%00`, `/ad%00min`, `%0A`, `%0D`, `%09`, `%7F` | 400 | No: NUL, C0 controls and DEL are refused after decoding |
| `/a%C2%85b` (U+0085), `%E2%80%AE` (right-to-left override), `%EF%BB%BF` (BOM) | accepted | W7 |
| raw `0xFF`, raw UTF-8 `é` | 400 | the target is visible ASCII |
| `/caf%C3%A9` | `café` | |
| `/caf%E9`, `%C0%AF` and `%E0%80%AF` (overlong `/`), `%C0%AE%C0%AE` (overlong `..`), `%C0%80` (overlong NUL), `%ED%A0%80` (surrogate), `%F4%90%80%80` (above U+10FFFF), `%E2%82` (cut short) | 400 | No: `Bytes.decodeUtf8` takes shortest forms only |
| `/a%`, `/a%4`, `/a%4G`, `/a%u0041` | 400 | |
| `/admin%20` | `admin ` | No route matches |
| `http://a?/admin`, `http://a?x=1/admin/delete` | `admin`; `admin`, `delete` | **Yes: W2** |
| `http://a\b/c`, `http://a@b/c`, `http:///admin` | `c`; `c`; `admin` | W2 |

Query: cut at `&`, then at the first `=`; repeats kept in order
(`x=1&x=2&X=3`); `;` is not a separator; `+` stays `+`; `%78=1` is the
name `x`; `request.query.lookup` gives the first **[read]**.

Headers **[run]**: names are tokens, lower-cased; a NUL, a non-token byte
or non-ASCII in a name is 400; a value with a control byte, DEL or bytes
that aren't UTF-8 is 400 (so a Latin-1 value is refused: a choice). Repeats are kept in order, and
`headers.get` gives the first (`repeat-header`): C2.

### W2: absolute-form targets (wrong)

```
GET http://public.example?/admin HTTP/1.1\r\nHost: public.example\r\n\r\n
```

`Http.Wire.originForm` skips to the first `/` after the scheme. RFC 3986
§3.2 ends the authority at the first `/`, `?` or `#`, so this target's path
is empty and its query is `/admin`; the reader answers the route `admin`
(`serve.out`, `spelling http://public.example?/admin`). A front end that
reads the target by the RFC and checks the path sees `/`. Whether a named
proxy forwards such a target unchanged I could not verify (HAProxy's docs
say only that a URI it is told to set "will be sent as is"; nginx's
`proxy_pass` without a URI passes the request URI "in the same form as sent
by a client", and whether that keeps an absolute form's authority I didn't
find out), so this is a real difference from the standard with an
unproved route to it.

Also, RFC 9112 §3.2.2: for an absolute-form target a server "MUST ignore
the received Host header field (if any) and instead use the host
information of the request-target". The reader does the opposite: `GET
http://other.example/admin` with `Host: public.example` gives the service
`host` = `public.example` (`t-abs-other-host`), while a proxy following the
RFC routed and authorised on `other.example`.

Fix: end the authority at `/`, `?` or `#`; then either put the target's
host in place of `Host`, or, in the spirit of D4179, refuse with 400 when
the two differ. I'd refuse: no client sends them different by accident.

### W3: `Host` isn't checked (wrong)

`Host: a/../b @c` and `Host: a, b` are accepted (`host-odd`, `host-list`).
RFC 9112 §3.2: a server MUST answer 400 to "a Host header field with an
invalid field value". A service that builds a link or a redirect from
`host` (a password-reset address is the classic) would use it. Fix: `Host`
is a host name or an address, an optional `:port`, nothing else.

### C1: a route has many spellings (a choice; question 1)

The reader drops empty segments and decodes every escape, so the route
`admin` answers `/admin`, `//admin`, `/admin/`, `///admin//`, `/%61dmin`
and `/%61%64%6D%69%6E` (`serve.out`). Each is defensible: RFC 3986 §2.3
says an escaped unreserved character is the same resource. But a check on
the path made in front of the service is only as good as the two programs'
agreement on spellings:

- nginx matches `location` "against a normalized URI, after decoding the
  text encoded in the `%XX` form, resolving references to relative path
  components `.` and `..`, and possible compression of two or more adjacent
  slashes" (`merge_slashes` is on by default), so nginx agrees with us on
  all six, and disagrees about `/x/../admin` (it sees `/admin`, we 404:
  the safe direction).
- AWS's Application Load Balancer evaluates path rules "only after URI
  normalization" (what that consists of isn't stated).
- Envoy's `normalize_path` and `merge_slashes` default to false, and it
  keeps escaped slashes unchanged, so an Envoy rule on `/admin` does not
  cover `//admin`.
- HAProxy's `path` "starts at the first slash and ends before the question
  mark"; the docs don't say it is decoded, and decoding and slash-merging
  are separate, opt-in `normalize-uri` actions, so a `path_beg /admin` rule
  very probably doesn't cover `//admin` or `/%61dmin` (inferred, not
  tested).

So behind Envoy or HAProxy with default settings, "deny `/admin` from
outside" is passed by `//admin`. The strict answer, matching D4179's
temper, is that a target with a second spelling is refused: 400 for an
empty segment (`//`), for a `.` or `..` segment, and for an escape of a
character that needs none (`%61`). As far as I know browsers and curl don't send any
of the three unasked (not verified). A trailing slash is the part a
service author would feel: today `/zones/` is `/zones`.

Related, for the HTTP client that is designed for but not built: a text
hole can hold `..` or `a/b`. `Http.Link.encode` writes `/` as `%2F` but
leaves `..` alone, so a handler that builds an upstream address from a hole
can be walked up a level. Refusing dot segments in the reader removes it.

### C2: `get` takes the first of a repeated header (a choice; question 2)

`Authorization: one` then `authorization: two` gives `get "authorization"`
= `one`. Where a proxy checks a different one, the check is bypassed.
What the proxies do: nginx answers 400 to a repeated `Authorization` (its
source, `ngx_http_process_unique_header_line`; not in its docs); HAProxy's
`req.hdr` "returns the last comma-separated value"; Envoy not verified. So
behind HAProxy a rule on the last value and a service reading the first
disagree. `X-Forwarded-For` is the common trap: ALB appends the client's
address to whatever the client sent, so the first item is the client's own
claim; that one is the service's to get right, but `get` returning the
first makes the wrong reading the easy one.

## 3. The response side

**Held [run].** 4,000 generated responses (`printer.py gen 5 4000`): status
codes including 204, 205, 304, 100, 600 and 0; methods `GET`, `HEAD`,
`head`, `Other "HEAD"`, `CONNECT`; header names and values including
`a\r\nset-cookie: admin=1`, a whole second response, NUL, bare CR and LF,
`Content-Length` in three cases, `content-length ` with a blank, a Unicode
hyphen, and three framing headers built as records with valid proofs;
bodies including a second response and all 256 byte values. Each output
was read by a separate reader (`printer.py check`): one status line, no
bare line end or NUL in the head, exactly one `content-length` equal to the
body, none for 204 and 304, no `transfer-encoding`, `connection` only as
asked, and nothing after the body. 0 bad; 2,014 headers were written and
5,949 were left out whole (refused by `Header.parse`, or a framing name).

- A header record with a line end doesn't compile (`reject/header-record`:
  `byComputing` can't prove `fine`), nor does `Http.Header.of` with one,
  nor `withHeader "content-length"`, nor a status record of 100.
- A length, encoding or connection header that does get into a response
  (built as a record, which compiles) is dropped by `toBytes`; the length
  written is the body's.
- `HEAD` gets the length and no body; 204 and 304 get neither, whatever
  the body.
- An `Other` method's text is never written, so nothing in it reaches the
  wire. `head` (lower case) is `Other "head"` and gets a body: correct,
  methods are case-sensitive and a proxy reads it the same way.
- A refusal's body is fixed text; nothing from the request is copied into
  it.

**W4: `toBytes` defaults `method` to `Get` and `close` to `False`
(a hazard in the signature) [read].** `response.toBytes` with no arguments
is what a first server loop will write. For a `HEAD` request that puts a
body on the wire where the client expects none (RFC 9110 §9.3.2), and on a
kept connection the body is read as the start of the next response: if the
body echoes anything of the request, that is a response of the client's
choosing, served to whoever shares the connection (a proxy's pool). Fix:
no default for `method`; better, take the request and the reader's `close`
together, so the loop can't pass the wrong ones.

**W5: `CONNECT` and 205 [run, read].** `CONNECT /x HTTP/1.1` is read as
`Other "CONNECT"` (`method-connect`), and a catch-all handler answering 200
is written with `content-length`. RFC 9110 §9.3.6: a server MUST NOT send
`Content-Length` in a 2xx to `CONNECT`, and a client ignores it and treats
what follows as a tunnel. Fix: the reader refuses `CONNECT` (501). And
§15.3.6: "a server MUST NOT generate content in a 205 response"; the
printer writes the body. Fix: `content-length: 0` and no body for 205.

**W6: header names [run].** `Http.Header.fine` lets a name hold any
visible ASCII but a colon and capitals, so `x(y)` is written as a header
name. RFC 9110 §5.1 names are tokens. No line can be forged from it (no
blank, colon or control gets through), but a strict client or proxy
refuses the whole response. Fix: names are `Http.Wire.isToken` characters.

## 4. Resources

Wall time of one run each, of which about 0.5 s is start-up; rough figures
**[run]** (`cost.out`).

### W1: every `next` starts again from the first byte (wrong)

`Http.Reader` holds only the buffer, and `next` is `Http.read` of all of
it. http.md §2.1 said the reader "keeps how far it has looked, so a client
that sends one byte at a time costs one byte's work each time, not a
rescan"; the built one rescans. For a body by length that is the head
parsed again each time; for a chunked body it is every chunk so far walked
again.

| Input | Size on the wire | Writes | Time |
|---|---|---|---|
| 2,000 one-byte chunks, one chunk per write | 12 KB | 2,011 | 0.9 s |
| 4,000 | 24 KB | 4,011 | 2.7 s |
| 8,000 | 48 KB | 8,011 | 9.3 s |
| 16,000 | 96 KB | 16,011 | 55 s |
| 1,000 one-byte chunks, one byte per write | 6 KB | 6,061 | 2.1 s |
| 2,000 | 12 KB | 12,061 | 6.7 s |
| 4,000 | 24 KB | 24,061 | 28 s |
| a 40 KB head, then a body one byte per write: 250, 500, 1,000 bytes | 40 KB + body | 40,000 + body | 2.1, 2.8, 4.0 s: about 2.5 ms per body byte |
| a body by length after a small head, one byte per write: 250,000, 500,000, 1,000,000 | the same | the same | 4.4, 9.4, 31 s |

Doubling the chunked input multiplies the time by four to six. The body
limit allows a million one-byte chunks; by the growth above that is days
of one core for 6 MB of traffic (estimated, not run). A megabyte body
behind the largest head, a byte per write, is about 40 minutes (estimated
from the 2.5 ms). An attacker needs nothing but a socket and small writes;
time limits (http.md §3.2) bound how long a request may take but not the
work done inside that time.

Fix: the reader remembers the head once it is read, how much body it has
counted, and where in the chunks it has got to, so each `next` does work in
proportion to the new bytes. The claim in section 5 is then about this
state and needs restating (`feedFeed` as it stands is about the buffer
alone). The last row is `Bytes.append` in `feed` growing with the buffer:
worth a look in the same change.

### What held

| Input | Result |
|---|---|
| 1 MiB body by length, read once | 0.5 s in all, 126 MB peak for the process (it starts near 190 MB with nothing to do, so the figure is noise) |
| 25,000 to 170,000 one-byte chunks (the largest is 1 MB of input), read once | 0.4 to 0.9 s: grows in step with the size |
| The largest request line as 4,000 segments, as 4,000 query pairs, as 2,700 escapes; 32 KB of headers on 99 lines; 100 empty headers | 1 to 6 ms a read (200 reads in 0.2 to 1.1 s) |
| 200 header lines | 431 |
| No line end, one byte per write | asks for more 8,192 times, then 501; 0.1 s |
| Headers with no blank line, 6 bytes per write | asks for more until 32 KB, then 431; 0.3 s |
| 1 MB of `[` as JSON; a 1 MB JSON string; 500,000 two-byte characters | refused by JSON's depth limit; read; read. No deep recursion in `Bytes.toText` at run time |

The most a connection can make the reader hold before it refuses: the
request line (8,192) and headers (32,768), then the body limit times the
chunk overhead. With sizes padded to 8 digits (`00000001\r\nx\r\n`), a
1 MiB body is 13 MiB of buffer. Bounded, and thirteen times what the limit
suggests. `feed` itself has no limit: bytes pipelined behind a complete
request are kept, so the server loop must stop reading from a socket while
a request is being answered.

## 5. The two claims

**"Any answer but `More` depends only on the bytes it was read from": held
[run].** `fuzz.py` builds one or two requests from a grammar (10 methods,
origin and absolute targets with good and bad escapes, 0 to 4 headers, no
body, a length, the length twice, or chunks with sizes in three spellings,
an optional empty line first), and damages two thirds of them with one to
three edits (insert a fragment such as `\r`, `\n`, NUL, a second length, a
fold; delete; overwrite a byte; turn CRLFs into LFs or a CR; truncate).
For every case, `probe.sw.txt` in `cuts` mode checks, at **every** cut
position, that a reader fed the two pieces and asked in between gives
either `More` and then the whole's answer, or the whole's answer at once,
with the same bytes left; and, when the whole isn't `More`, that the answer
and the bytes left are unchanged with each of 10 suffixes appended (line
ends, a last chunk, a second request, a length header, `0x00 0xFF`).

| Run | Cases | Cut positions | Mix of answers | Failures |
|---|---|---|---|---|
| seed 1, default limits | 1,500 | 203,948 | | 0 |
| seed 11, default limits | 20,000 | 2,738,213 | 5,751 complete, 11,797 refused (400, 505, 417, 501, 413), 2,452 more | 0 |
| seed 12, limits of 40, 60, 3 lines and 10 bytes | 20,000 | 2,037,001 | 3,640 complete, 14,028 refused (400, 431, 414, 505, 413, 417, 501), 2,332 more | 0 |

41,500 cases, about 5 million cut positions, 0 failures. To see that the
check can fail, I ran seed 1 against a copy of the library with one line of
`Http.Wire.chunks` changed (`bytes.length < 10` to `< 3`, so a size line
can be judged before its line end has come): 91 of 1,500 cases failed.

**"A refused connection stays refused": held [run, read].** In the same
runs, whenever the first piece alone was refused, the reader was fed the
rest and asked again: the same refusal every time. By reading: `next`
returns the reader unchanged on `Refused`, and a refusal depends only on a
prefix, which the first claim covers.

The claim has an edge the doc comment should state: it is `Http.read`'s and
`Reader.next`'s, for as long as the caller keeps the reader. Nothing stops
a caller from starting a new reader on the same connection.

## Smaller notes

- **W7.** Decoded targets and header values refuse C0 controls and DEL,
  not U+0080 to U+009F, U+2028 or U+2029 (`t-c1-control`, `value-utf8`).
  A log viewer that breaks lines at U+0085 shows a forged line. Fix:
  refuse the C1 range and the two separators in a decoded target; for
  header values it is arguable.
- **W8.** `GET / HTTP/1.1\rX\r\n` is 505 because the version starts with
  `HTTP/`; a bare CR should be 400.
- `Reader.next` after a request that asked to close goes on to read the
  next one. The loop must stop; a `closed` state in the reader would make
  it impossible to forget.
- `Host` is required of HTTP/1.0 too; `OPTIONS *` is 400; `Expect` is 417
  (http.md §2.4). Choices, all on the safe side.
- `Connection: close` is recognised through `Text.trim`, which may trim
  more than blanks; it can only close more often.

## Questions for Matt

Only the two a service author would notice. Both on the decisions page as
the orchestrator numbers them.

1. **One spelling per route?** Today `//admin`, `/admin/` and `/%61dmin`
   all reach the route `admin`, which lets a request past a path rule in a
   proxy that doesn't normalise (Envoy and HAProxy by default). Change:
   400 for an empty segment, a `.` or `..` segment, and an escape of a
   letter, digit, `-`, `.`, `_` or `~`. Effect: a path check in front of
   the service and the service's router can't disagree; `/zones/` stops
   being `/zones` (a 400, or a 404 if a trailing slash is kept as a
   spelling of its own). **Recommend: yes, with the trailing slash a 404**,
   and a route that wants both says so.
2. **A repeated header that should come once?** Today `headers.get` gives
   the first of two `Authorization` lines. Change: the reader refuses (400)
   a repeat of `authorization`, `content-type`, `cookie` and the other
   headers RFC 9110 defines as single-valued, as nginx does for
   `Authorization`; `get` is unchanged for the rest. Effect: a proxy and
   the service can't check different credentials. **Recommend: yes.**

## Findings worth tickets

1. W1: the reader keeps its place (Opus; restates the reader's theorems).
2. W2 and W3 together: absolute-form authority and `Host` checking.
3. W4: `toBytes` takes the method and `close` without defaults.
4. W5, W6, W7, W8 and the underscore hardening as one small lane.
5. A `closed` state in `Http.Reader` after a request that asks to close.
6. The fuzz check as a test: `fuzz.py`'s generator ported to Stitchwort or
   its cases committed as a seed, a few hundred cases in the quick tier.

## Running the probes

With `SW` a compiler and `STD` this branch's `crates/elab/src/std`:

```
python3 cases.py                                  # writes cases.in, serve.in
$SW run --std-dir $STD probe.sw -- read  < cases.in    # cases.out (232 requests)
$SW run --std-dir $STD probe.sw -- serve < serve.in    # serve.out
python3 fuzz.py 11 20000 > f11.in; $SW run --std-dir $STD probe.sw -- cuts < f11.in
python3 fuzz.py 12 20000 small > f12.in; $SW run --std-dir $STD probe.sw -- cutsmall < f12.in
python3 printer.py gen 5 4000 > pr.in; $SW run --std-dir $STD printer.sw < pr.in > pr.out
python3 printer.py check pr.in pr.out
$SW run --std-dir $STD cost.sw -- chunks-each 16000    # kinds are in cost.sw's main
$SW run --std-dir $STD deep.sw -- brackets 1000000
```

The `.sw` files are stored as `.sw.txt`; copy them to `.sw` to run. The
files in `reject/` are each expected not to compile. The fuzz inputs are
not stored: the seeds reproduce them.

## Not done, not verified

- No real proxy was run in front of the reader: every statement about
  nginx, HAProxy, Envoy and ALB is from their documentation (or, for
  nginx's repeated `Authorization`, its source), read on 23 Dec 2026.
  Whether HAProxy's `path` is undecoded, and whether any of them forwards
  an absolute-form target unchanged, is inferred or unknown, as marked.
- The million-chunk and megabyte-trickle costs are extrapolated.
- The server loop doesn't exist yet, so timeouts, how many bytes are read
  ahead, and what is passed to `toBytes` could only be reviewed as hazards.
- Sources for sections not quoted above: RFC 9112 and RFC 9110 at
  https://www.rfc-editor.org/rfc/rfc9112.html and `rfc9110.html`; RFC 3986
  at `rfc3986.html`; Envoy's connection-manager reference
  (https://www.envoyproxy.io/docs/envoy/latest/api-v3/extensions/filters/network/http_connection_manager/v3/http_connection_manager.proto);
  HAProxy 3.2's configuration manual
  (https://docs.haproxy.org/3.2/configuration.html); AWS's ALB pages
  (https://docs.aws.amazon.com/elasticloadbalancing/latest/application/rule-condition-types.html,
  `x-forwarded-headers.html`).
