# A header as part of an endpoint

SW-8646, 26 December 2026. A design; nothing here is in the library. The code is from [endpoint-headers.sw](endpoint-headers/endpoint-headers.sw), a prototype on today's library whose five tests pass.

## The problem

An [`Http.Endpoint`](../../crates/elab/src/std/Http/Endpoint.sw) describes a call once: method, path, body and answers. A header isn't in it. For an idempotency key (a text by which the service knows a repeated request) the caller must remember `(headers := [("idempotency-key", key)])`, and the service must take the whole request and look. If either forgets, or spells it differently, everything compiles.

**What makes it hard.** The client prints a path from what its holes hold, and that gives a request, not a failure. But no header can hold a line end. Worse than being refused is being changed on the way: a reader takes the spaces off both ends of a header's value ([RFC 9110 §5.5](https://www.rfc-editor.org/rfc/rfc9110.html#section-5.5)), so `" k"` arrives as `"k"`. The same section asks new headers to keep to ASCII.

Paths have a small case of this already: a text hole holding `""`, `.` or `..` has no address, and the call is a `BadCall` when it runs.

## What others do

| Library | A header is | A value no header can hold |
|---|---|---|
| [Servant](https://hackage-content.haskell.org/package/servant-client-core-0.20.3.0/docs/src/Servant.Client.Core.HasClient.html) (Haskell) | part of the API's type, one more argument of the client's function. [Optional unless it says `Required`](https://hackage-content.haskell.org/package/servant-0.20.3.0/docs/Servant-API-Modifiers.html) | not mentioned; the client's instance shows no check |
| [Tapir](https://tapir.softwaremill.com/en/latest/endpoint/ios.html) (Scala) | an input of the endpoint, `header[T](name)`, joined to the others in a tuple | not mentioned on that page |
| http4s (Scala) | not part of a shared description | until 2021 it was sent, and let a caller's text start a new header. Since [the fix](https://github.com/advisories/GHSA-5vcm-3xc3-w7x3), line ends become spaces, and a header with a bad name is dropped |
| [`headers`](https://docs.rs/headers/latest/headers/trait.Header.html) (Rust; axum reads with it) | a type of its own, with `decode` and `encode` | "`encode` … should be infallible": errors "should have been caught when parsing or constructing this value" |

Servant and Tapir agree on where the header goes: with the other inputs. Rust's answers the hard part: make the value's type unable to hold what can't be sent. Changing the value or dropping the header, as http4s does, is wrong for an idempotency key: two keys could become one, or none.

## The proposal

**A header is a hole of the path**, beside `.query` and `.body`:

```stitchwort
type OrderKey = new HeaderText

def OrderKey.hole: HeaderHole OrderKey := HeaderHole.text "idempotency-key" |> .as OrderKey (.value)

def Shop.book: Endpoint ((Text, OrderKey), Order) Booked :=
  Endpoint.on Post
    (Path.from "shops" |> .hole (Hole.text "shop") |> .header OrderKey.hole |> .body Order)
    Booked
    (status := Status.created)
```

(In the prototype `.header` is a function called `headed`, since a file can't add to the library's names.)

**The call** gives the key with the rest, and one without it doesn't compile:

```stitchwort
Shop.book.call shop (("leith", key), { bike = "tandem" })
```

**The service** is given it, already read:

```stitchwort
def booked: (asked: ((Text, OrderKey), Order)) → Booked
  | ((shop, key), order) => …
```

**The refusals.** A request without the header, with two of them, or with one that doesn't read, never reaches the handler:

```json
400 {"code":"bad_header","message":"idempotency-key: this needs the header"}
```

400 is also what the [draft for `Idempotency-Key`](https://www.ietf.org/archive/id/draft-ietf-httpapi-idempotency-key-header-07.html) asks for when a required key is missing. (That draft writes the value in double quotes. Many APIs don't, and a hole of the program's own can do either.)

**The value that can't be sent** can't be made. `HeaderText` is text that arrives as it left: printed ASCII, not empty, no space at either end. In the source, `HeaderText.of "k\n1"` doesn't compile. For text known only when the program runs, `HeaderText.parse` gives an `Option`:

```stitchwort
match HeaderText.parse key with
  | None => …      -- the customer's mistake: a 422, say. Nothing has been sent
  | Some key => …
```

So the refusal happens where the text comes in, and the program can say whose mistake it was. Trial 9 found the opposite: a customer's line end was reported as the carrier's outage. A hole for a number, a day or a list of words needs none of this, since what those print can always be sent.

**Each side alone (D4229).** Since the header is in the path, neither side needs the endpoint. `Client.call Post shop path (("leith", key), order) Booked` sends it to somebody else's API, and `Route.on Post path handler` reads it from callers of any kind. Both kinds are in the tests: a caller that writes its headers by hand, and a service that isn't ours.

## Ways not taken

- **Fail when the call is made**, as `""` in a text hole does: the hole takes any `Text`, and a bad one is a `BadCall`. It is less to write: no `HeaderText`, no `match`. But the compiler says nothing, and the mistake shows up far from its cause. A path's print would also have to carry a fault, as a request can't hold a bad header.
- **`Endpoint.header`, outside the path.** `Client.call` and `Route.on` would then need it separately, and each side alone would be the harder way.
- **A header for every call**, such as an API's version, is no hole. `Client.withHeaders` does that for the caller already.
- **A token.** `signedIn` stays the way to send one, so that no call forgets it and no log shows it. A hole named `authorization` shouldn't compile.

## What it takes

- `Http.HeaderText` and `Http.HeaderHole`, with holes for text, numbers, days and spelled words; `Path.header` for a header that must be there, and `Path.headerIfAny`, giving an `Option`. Two names, where `.query` has one, because a missing key is usually a mistake and a missing query parameter usually isn't.
- The proof that a `HeaderText` is always a fine header, so nothing is dropped. The prototype goes through `Http.Header.parse`, whose `None` can't happen there but isn't proved impossible.
- Compile-time checks of the name: the ones `Client.call` makes of `headers`, and no header twice in one path. `accept` and `content-type` are refused as well: OpenAPI [ignores them](https://spec.openapis.org/oas/v3.1.0.html#parameter-object) as parameters.
- **A clash to close.** Today `(headers := …)` at a call takes the place of a header that the path wrote, and the typed key is lost in silence (the last test shows it). For a header that is in the path this must not compile.
- The OpenAPI document lists it, `"in": "header"`, `"required": true`.
- `Http.Endpoint.Arrives` and the law on it extended: what the caller gives is what the handler gets.

My guess is one lane of an hour or two.

## For Matt

1. **Build it, as a hole of the path?** Recommended: yes, when a service of ours needs it. It is a convenience until then, since both sides can do it by hand.
2. **Is a text that can't be sent refused by its type (`HeaderText`), or when the call is made (`BadCall`)?** Recommended: by its type. It costs a `match` wherever such a text comes in from outside.
