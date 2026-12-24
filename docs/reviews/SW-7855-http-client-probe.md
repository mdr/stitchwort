# The HTTP client, written as a program (SW-7855)

24 December 2026. [http-client.md](../proposals/http-client.md)'s design
over a scripted network, with the guide's quote service asking a second
service for its rates. In [http-client-probe/](http-client-probe/):
`stitchwort test quotes.sw` (10 tests, 1 theorem); `stitchwort run
quotes.sw` prints what the quote's caller sees for 13 kinds of answer;
`mistakes.sw.txt`, nine refused programs and their messages.

**Assumed, not decided by Matt:** `http://` only (question 1); the
`Endpoint` value (question 2). Also the paper's own calls: 5 s a call,
redirects not followed, an answer with no stated end refused. Retries, the
kept connection and `Http.Origin.of` were not written. Nothing puts a row
of abilities in a type's argument, and nothing in the paper needs to.

**In short.** The design works today and reads well. The client is 143
lines of code: reader, deadline, typed calls and `Endpoint`. A call costs
its caller an ability and a 14-line handler, half of it deciding what each
failure means. Three things need changing: the paper's handler shuts out a
service with its own refusal type, it reads any 404 as a "no", and a
failed call leaves no trace in the log.

## What worked as the paper says

- **One definition, both sides.** The server's handler must return a
  `Rate`, the client gets one, and a changed field breaks both when built.
- **`Net` twice in a row (SW-7738).** Both refusals are as the paper says:
  ``E-DUPLICATE: `Net` appears twice in this row``. Its way out works:
  `Client.overNet` takes a program that may also use `Net`. Server and
  client run on one scripted network, the caller's bytes going in and the
  dialled peer's request coming out.
- **SW-7768's printing responder is the same trick**, with `IO`: the inner
  program's row names the ability the outer one performs. With that
  branch's `Serve.sw`, a route may also put `Client.real` on itself; I ran
  that on loopback, and `curl` got its 503. The paper's "a handler that
  calls `Net.real` itself is refused" (§1.2, §11.2) ends when it merges.
- **The server's reader is reused** for headers, lengths and chunks.
- **A rule on the answer's type crosses the network.** `Rate` holds
  `pencePer100g ≤ 15`, so a rate of 700 is `Misread`, and "no quote is over
  £47.50" is still proved, though the rate now comes from outside.

## The failures, as the quote's caller meets them

| The rates service | The caller gets | After |
|---|---|---|
| refuses the connection | 503 `rates_unavailable` | 0 s |
| says nothing, or a byte a second | 503 `rates_unavailable` | 5 s |
| hangs up half-way, or resets | 503 `rates_unavailable` | 0 s |
| answers 500, or a 404 that isn't its own | 502 `rates_refused` | 0 s |
| sends the wrong shape, a broken rule, no end, or not HTTP | 502 `rates_misread` | 0 s |
| says 404 `no_such_postcode` | 422 `no_delivery` | 0 s |

Times are the scripted clock's. A forgotten case is `E-NONEXHAUSTIVE`.

## What didn't fit

1. **One `Throw` a row: the client escapes it, the paper's handler
   doesn't.** `send` and `call` return a `Result`, so they leave the row
   alone. But `Zones.overHttp` throws `ApiError`, so a service that refuses
   with its own type can't run under it: `` `Throw` is used with different
   arguments: `Refusal` and `ApiError` ``. Two ways out, both tested:
   - *The handler is told what a failure is.* `Rates.overHttpOr (down:
     Problem → err)` throws whatever type the service throws. This keeps
     the 503.
   - *`Fail`*, the database probe's answer (SW-7851). It fits here too, but
     only for an author who doesn't mind a 500: another service being down
     is ordinary and deserves a 503, where a broken database doesn't.

   So the common rule is **a library never throws its own error type**: it
   fails, or returns the error. A function that performs database calls
   with `Fail`, asks for rates and refuses with its own type checks under
   `overHttpOr` (with a stand-in for `Sql`).
2. **A 404 is not always a "no".** The paper's handler turns every 404 into
   `None`. Pointed at a service without that route, it tells customers "we
   don't deliver there" (run: 422). The library's own missing route is a
   404 too, `no_such_route`. Match the refusal's `code`, not its status.
3. **A failed call leaves nothing in the log.** The reason is "a text, for a
   log" (§3), but the server prints a reason only for a `Fail`. Handled
   properly, an outage is a 503 and the log says nothing (tested). After
   SW-7768 the handler can print it, if each author remembers.
4. **What was asked for may have no address.** A customer's empty postcode
   makes `Http.Request.to` give `None`, and `Problem` has no case for that.
   Counted with the other failures it is a 503 for the customer's mistake
   (run), so the probe adds `Unaddressed`.
5. **Reading back a printed response doesn't give the same response**
   (§7.3): it has `content-length` and `connection` besides. State the law
   on status and body, or have the reader drop the framing headers.
6. **`Http.Wire.framing` answers "length 0" when no length is given**, right
   for a request and wrong for a response. A client that reuses it must
   check first.

## What `Net` would need

- `connect: (Net.Peer, Duration) → Result Socket Net.Error`, as §9 says,
  and its errors: the probe's refused connection had to be `Other`.
- Scripted peers of their own, found by address. The probe has none, so
  `connect` takes the script's next *caller*. That works, but callers and
  peers must be listed together in order of connection, and
  `Faults.accept` and `stopAfter` count both.

## Which language gaps bite

Only the one `Throw`. Its message names the two types but not the way out;
a note could say "return it, or take it as a parameter". Naming `Throw` in
the row of the program a handler takes, as well as in its result, is easy
to forget and easy to fix. Neither needs a language change.

## What I'd change in the paper

- §0, §1.2: teach `overHttpOr`, and match on `code`.
- §3, §5: add `Unaddressed`; say who logs the reason.
- §4: out of date for the better. Paths now print a body, and
  `Http.Request.to` builds the request, so `Endpoint` is about 40 lines and
  stage 6 can join stage 1. `.request` prints now too, but only the held
  request's headers and body: its query is left out, as
  `Http.Path.ofRequest`'s doc says, so an endpoint must still refuse such a
  path.
- §7.3: points 5 and 6. §8.4: peers by address.

## The paper's questions for Matt

1. *TLS by the host's library:* untouched; still his.
2. *`Endpoint`:* works as proposed, for about 40 lines. The recommended
   "yes" is stronger.

New, when this is scheduled: should a refusal be able to carry a reason
that the server prints and never sends? Recommended: yes, as a field of
`ApiError`; point 3 then needs no ability and nothing to remember. Not
tried here.
