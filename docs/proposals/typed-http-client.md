# Calling somebody else's JSON API: what the best typed languages do, and what to take (SW-8593)

26 December 2026. A survey of HTTP clients in Unison, Scala, Haskell, Lean and others, then a second look at our own design of 23-24 December ([http-client-page.md](http-client-page.md), [http-client.md](http-client.md)), which mostly had calls between our own services in mind. Nothing here is built. The programs in [typed-http-client/](typed-http-client/) check and pass with batch 72's compiler, on a 30-line stand-in for the client.

## The page that stands alone

**What the best ones do.** Four designs really differ.

1. *A request is a value, and it carries the reader of its answer.* Scala's sttp is the clearest. The type of the answer says a call can fail two ways (a refusal, or a body that isn't the type), and nothing is sent until a "backend" is given, which a test replaces:

   ```scala
   val response: Response[Either[ResponseException[String], Repo]] =
     basicRequest.get(uri"https://api.example.com/repos/$name")
       .auth.bearer(token)
       .response(asJson[Repo])
       .send(backend)
   ```

2. *An API is described once, as a value (or a type), and the client, the server and the document all come from the description.* tapir, zio-http and Effect's HttpApi use a value; Haskell's servant uses a type. zio-http's:

   ```scala
   Endpoint(RoutePattern.GET / "books").query(HttpCodec.query[String]("id"))
     .out[Book].outError[NotFoundError](Status.NotFound)
   ```

3. *The program speaks its own domain, and a handler turns that into HTTP.* Unison, the only other language built on abilities, does this, and its HTTP ability has exactly one operation: `tryRequest : HttpRequest ->{Http} Either Failure HttpResponse`. Everything else is ordinary functions over it.

4. *The client is generated* from the API's published document (OpenAPI: progenitor in Rust, openapi-fetch in TypeScript, smithy4s in Scala) or from a sample of its JSON (F#'s type providers).

For JSON there are two camps: readers written by hand as small functions (Elm, Gleam, Unison), whose errors are the best liked because they say where and what; and readers written from the type (Haskell's aeson, Scala's circe, Lean's `deriving FromJson`), which are shorter and need marks for every way the API's spelling differs from the type's.

**What suits Stitchwort.** We already chose 3 on top of 1, with 2 as an open question, and the survey says that was right: it is Unison's shape, with sttp's typed answer and tapir's shared description added. Our `@[json]` is in the second JSON camp but gives errors as good as the first's (`data[0].amount: expected a whole number in quotes, found 1250`, run today), and it is the only one surveyed where "what is written is read back" is a theorem, not a test. So: keep the design, and change four things for APIs that aren't ours:

- a refusal must carry the other side's body, to be read as *their* error type, not only our own `code`;
- a token on every call is a handler in front of the client (it works today, below), so no call can forget it (a token that isn't a legal header value must fail, which the sample doesn't do yet: §3);
- https stops being a side lane: without it not one public API can be called;
- `@[json]` needs three additions for outside JSON, the first of which blocks almost every real API: a type such as `Paid | Open` is written `{"tag":"Paid"}`, and `"paid"` isn't read.

Generated clients (4) are the right end for big APIs, as a tool that writes ordinary source; not yet.

**The same small program.** All of this checks today on the stand-in, except the two lines marked WANTED ([tasks.sw](typed-http-client/tasks.sw), 5 tests):

```
@[json]
type Repo = {
  @[json.name "full_name"] fullName: Text,
  owner: Owner,                                   -- a nested record
  description: Option Text,                       -- null or missing
  @[json.name "stargazers_count"] stars: SafeNat
}

def Tracker.repo: Path (Text, Option Text) :=
  Path.from "repos" |> .hole (Hole.text "name") |> .query (Hole.text "fields")

def repo (name: Text): {Client} Result Repo Problem := call Get Tracker.repo (name, Some "brief") Repo

def main(): {IO, Fail, Partial} () := Net.real (() => …
  Http.Client.overNet (() =>                      -- WANTED: the real network, with https
    Tokens.fromEnv "TRACKER_TOKEN" (() =>         -- WANTED
      Client.signedIn (() => … repo "wort" …))))  -- every call inside carries the token

test "an expired token is renewed and the call made again" :=
  (Tokens.stale (() => Client.answeredBy Tracker.guarded (() => Client.signedIn (() => repo "wort"))))
    .map (.stars.toNat) |> .toOption == Some 3
```

The test's fake API is a list of routes on the same paths the calls use, answered in memory. A wrong answer says where: `/repos/wort?fields=brief: owner: expected an object, found "ada"`.

**What is missing**, in the order I would build it (agent time; the database library's stages took 13 to 60 minutes each):

| | What | About |
|---|---|---|
| 1 | `@[json]` for outside JSON: plain-text enums; a case for tags we don't know; a number that may come quoted or not | 45 min |
| 2 | The client's first lane as designed (typed call, fakes), with a refusal that keeps the body, `signedIn`, and a paging helper | 45 min |
| 3 | https (D4228) | 45 min to measure, then 1 to 2 h |
| 4 | The client over the real network | 80 min, two lanes |
| 5 | `Endpoint` with the refusal's type in it (D4229) | 40 min |
| 6 | A guide chapter that calls a real public API, tested on recorded answers | 40 min |
| later | A tool that writes the types and calls from an OpenAPI document | 2 to 3 h, a guess |

Three questions for Matt are at the end: which comes first, an outside API or our own services; plain-text enums; and the generator.

---

## 1. The survey

Done before I read our own design. Every claim has a source in §8; code marked *quoted* is from the page named, and code marked *assembled* is put together from quoted pieces and was not compiled by me. What I could not find is in §7. Versions are those the pages showed on 26 December 2026.

The five tasks: (1) GET one thing with a path and a query parameter into a record with a renamed field, a nested record and an optional field; (2) POST a record, one type on 201 and another on 422; (3) an untidy API that isn't yours; (4) a bearer token on every call, renewed when it runs out; (5) a test with no network.

### 1.1 Unison (http 16.1.0, 15 June 2026; json 1.4.2, 14 May 2026)

The nearest relative: abilities and handlers.

```unison
ability client.Http where
  tryRequest : HttpRequest ->{Http} Either Failure HttpResponse

client.Http.get : URI ->{Exception, Http} HttpResponse
client.Http.get = Either.toException << tryGet

client.Http.run : '{g, Http} a ->{g, IO, Threads} a
```

(*quoted*, from Unison Share's definitions.) One operation; `get`, `post` and the rest are functions over it; `Http.run` is the handler that reaches the network, `runPooled client` one that shares connections. Task 1, *quoted* from the README:

```unison
query = Query.empty & ("q", "Unison Programming Language")
uri = URI Scheme.https (Some google) path (toRawQuery query) Fragment.empty
Http.run do Http.get uri
```

What comes back is a response whose body is bytes. The README: "it is up to the user to further interpret those bytes ... In the future we may add more helper methods for common use-cases." JSON is read by a decoder written by hand, itself in an ability (*quoted*):

```unison
book = do
  title = at! "title" text
  pages = at! "pages" Decoder.nat
  sellers = at! "sellers" (Decoder.array text)
  (title, pages, sellers)
```

- **Task 2.** A status other than 2xx is not a failure: "It is left up to the user to determine whether they want to treat a `404` as an error or as an expected case." The caller matches on the status and runs one decoder or the other.
- **Task 3.** A union by its tag: `nested "tag" nat "value" cases 0 -> … | 1 -> … | t -> fail ("unknown tag: " ++ …)`. `optional` gives `None` where the decoder fails; unknown fields are never looked at; dates and quoted numbers are whatever the hand-written decoder says. Paging: nothing in the library.
- **Task 4.** `HttpRequest.addHeader : Text -> Text -> HttpRequest -> HttpRequest`, on each request. I found no handler that adds a header to every call, though the ability's shape allows one.
- **Task 5.** A program's `Http` requests go wherever its handler sends them, so a test supplies a handler of its own. The library's `client.test` namespace exists (`testGet`, `redir_response_text`, …); I could not read what it offers.
- **The compiler catches** nothing about an API: a path is a value, a decoder is a function. **The error**: "Errors are reported nicely, with a path to the error, and the syntax tree at that location": `DecodingFailure "expected: text" [ArrayIndex 0, ArrayIndex 2] Null`. **In the types**: `{Http, Exception}`, or an `Either Failure` from the `try` forms; a refusal is a value.
- **Unison Cloud** is different in kind: between its own services there is no HTTP and no JSON. `Services.call : ServiceHash a b -> a ->{Services, Remote} b`; a wrong argument is "a type error at compile time", and "there's no serialization code to write" (the blog post of April 2023; I could not reach the current documentation).

So the language most like ours has the thinnest client surveyed: the ability, and by-hand JSON. Its typed calls stop at its own cloud's edge.

### 1.2 Scala

**sttp client 4.2.0.** The request is a value, the reader of its answer is part of it, and the answer's type follows. *Assembled* from the JSON, authentication and stub pages:

```scala
import sttp.client4.*, sttp.client4.circe.*, io.circe.generic.auto.*

val backend = DefaultSyncBackend()
val response: Response[Either[ResponseException[String], Repo]] =
  basicRequest.get(uri"https://api.example.com/repos/$name?fields=brief")
    .auth.bearer(token)
    .response(asJson[Repo])
    .send(backend)
```

- **Task 2** has a reader of its own: `asJsonEither[E, B]: ResponseAs[Either[ResponseException[E], B]]`, which "uses different deserializers for error and successful (2xx) responses". `asJsonOrFail[B]` throws for those who don't want the `Either`.
- **Task 4.** `.auth.bearer(token)` on a request. Renewing isn't in the library; the documented place for such logic is a wrapper around the backend ("transforming the request before sending it to the delegate"; digest authentication is done that way, `DigestAuthenticationBackend(myBackend)`).
- **Task 5.** A stub backend: `.whenRequestMatches(_.uri.path.startsWith(List("a", "b"))).thenRespondAdjust(""" {"username": "john", "age": 65 } """)`; the stub's text goes through the request's own reader. `RecordingBackend` keeps what was sent, for assertions.
- **In the types**: refused-or-misread is `ResponseException`; a connection failure is an exception or a failed effect, not in the type. Retries are under "Resilience" in the documentation (page not reached).

**JSON for it.** circe: readers written from the case class (`io.circe.generic.auto`), or by hand; a date by `Decoder.decodeString.emapTry { str => … }`; a renamed field by `forProduct2("first_name", "last_name")`; unknown fields ignored unless strict, and then: `DecodingFailure at : Unexpected field: [likesCats]; valid fields: firstName, lastName`. jsoniter-scala: `JsonCodecMaker.make`, a codec written at compile time by a macro. zio-json: not looked at.

**tapir 1.14.5.** An endpoint is a value with four type parameters (input, error output, output, capabilities), from which "each mapping can be used to generate a server or a client", and documents. As a client: `SttpClientInterpreter().toRequest(endpoint, baseUri)` is `I => Request[DecodeResult[Either[E, O]], R]`. So three layers show in the type: couldn't decode, the API's declared error `E`, the answer `O`; `toRequestThrowDecodeFailures` and `toRequestThrowErrors` peel them off.

**zio-http 3.x.** The same idea: the endpoint quoted on the first page, an `EndpointExecutor` as the "typed client", `OpenAPIGen.fromEndpoints(…)` for the document.

**http4s 0.23.39.** Lower: `client.expect[A](req)(implicit d: EntityDecoder[F, A]): F[A]`, failing with `UnexpectedStatus` ("unexpected HTTP status: $status for request $requestMethod $requestUri"); `expectOr` to say what a refusal becomes; retries, redirects and logging as "middleware", functions from a client to a client. For tests, `Client.fromHttpApp(app)`: "Creates a client from the specified HttpApp. Useful for generating pre-determined responses for requests in testing": the server's own routes, in memory. Unison's README says its library "was heavily inspired by" http4s.

**smithy4s 0.19.14.** The API is written in Smithy, a description language, and Scala is generated from it: `SimpleRestJsonBuilder(HelloWorldService).client(client).uri(…).resource` gives an object with a method per operation, `c.hello("Sam", Some("New York City"))`. How errors are typed: page not reached.

### 1.3 Haskell

**servant-client 0.20.3.0 (4 June 2025).** The API is a type; the client is computed from it (*quoted*):

```haskell
type API = "position" :> Capture "x" Int :> Capture "y" Int :> Get '[JSON] Position
      :<|> "hello" :> QueryParam "name" String :> Get '[JSON] HelloMessage
      :<|> "marketing" :> ReqBody '[JSON] ClientInfo :> Post '[JSON] Email

position :<|> hello :<|> marketing = client api
-- position :: Int -> Int -> ClientM Position;  hello :: Maybe String -> ClientM HelloMessage
res <- runClientM queries (mkClientEnv manager' (BaseUrl Http "localhost" 8081 ""))
```

- **The compiler catches** everything the type says: a path piece, a parameter's type, the body. **Only when run**: that the server is that type.
- **In the types**: one `ClientM`, one `ClientError` for every failure; a second answer type for a 422 isn't in the tutorial's API.
- **Streaming** is in the type: `StreamGet NewlineFraming JSON (SourceIO Position)`, read inside `withClientM`.
- **Records of routes** (`NamedRoutes`: "Combinator for embedding a record of named routes into a Servant API type") replace the `:<|>` pattern, whose order must match the type's. The cookbook page for them was not reached.
- **Complaints.** The functions come out of a pattern match in the type's order. Type errors: a 2021 thread reports a team leaving servant over hour-long builds, with commenters calling its errors hard to decode ("definitely pretty bad"); servant since has a module of custom type errors (`Servant.API.TypeErrors`). This is anecdote, and old; I found nothing measured.

**req 4.0.1.** A request as a function call, with types that refuse nonsense (*quoted*): `req POST (https "httpbin.org" /: "post") (ReqBodyJson myData) jsonResponse mempty`. `https` builds a `Url 'Https`; `oAuth2Bearer` is an `Option 'Https`, so a token can't be sent over plain http ("force the user to use HTTPS at the type level"); GET is `'NoBody`, so a body on a GET doesn't compile. Options join with `<>`. It retries by default on timeouts. Failures are exceptions (`VanillaHttpException`, `JsonHttpException String`). wreq and http-client: not looked at.

**JSON.** aeson 2.3.3.0: readers from the type, with `Options` for the API's spelling (`fieldLabelModifier`, `omitNothingFields`, `sumEncoding` with `TaggedObject { tagFieldName, contentsFieldName }`, `rejectUnknownFields`). Its messages carry a path: `Error in $.x.a[2]` then the expected and encountered kinds, `Error in $: key "contents" not found` (from its test suite, by search; the wording varies by version). autodocodec 0.7.0.0 (8 October 2026): one codec value, written by hand,

```haskell
instance HasCodec Example where
  codec = object "Example" $ Example
    <$> requiredField "text" "documentation for the text field" .= exampleTextField
    <*> requiredField "int" "documentation for the int field" .= exampleIntField
```

from which come the writer, the reader, a JSON schema and an OpenAPI schema. Its README: "While we don't provide any actual guarantees, we do have tests for ... Encoding and decoding roundtrips through JSON."

### 1.4 Lean 4 (reference manual for 4.38.0-rc2)

- **HTTP.** `Std.Http` is, in its own words, "A low-level HTTP/1.1 server implementation for Lean" whose "core protocol logic doesn't perform any actual I/O itself". No client, and no mention of TLS. A community client (`hargup/http-client`, updated 6 November 2026) runs `curl`; its results are `IO (Except HttpError Response)` with five cases (`parseError`, `connectionError`, `timeoutError`, `protocolError`, `systemError`), and the body is text.
- **JSON.** `class FromJson (α) where fromJson? : Json → Except String α`, with `deriving FromJson, ToJson`; `none` is `null`. The error is a string.
- **Proofs.** I found none about either: no theorem that a derived reader undoes its writer, none about the protocol code.

So the one surveyed language with a prover has the least here. What we have (a codec whose round trip is a theorem per type, a reader with proved laws) has no counterpart I could find.

### 1.5 Others, for the one thing each does best

- **Elm (http 2.0.0): every failure in one small type.** `type Error = BadUrl String | Timeout | NetworkError | BadStatus Int | BadBody String`. A request is a record with `timeout : Maybe Float`. Decoders are by hand; an error is a tree, `Field String Error | Index Int Error | OneOf (List Error) | Failure String Value`, printed as "Problem with the value at json.x[2]:" and the value itself.
- **Gleam (stdlib 1.3.2): the plainest by-hand reader.** `use name <- decode.field("name", decode.string)` a line a field; `optional_field(key, default, …)`; a union by reading the tag and choosing a decoder; the error is `DecodeError(expected: String, found: String, path: List(String))`.
- **F# (FSharp.Data): types from a sample.** `type Simple = JsonProvider<""" { "name":"John", "age":94 } """>` and `simple.Age` is an `int`; a property missing from some samples becomes an option. The price: "a runtime error may occur" when data doesn't match the sample, on access, and by default a missing field is an empty string or NaN.
- **TypeScript.** openapi-fetch 7.x: `createClient<paths>(…)`, then `client.GET("/blogposts/{post_id}", { params: { path: { post_id: "123" } } })` gives `{ data, error }`, both typed from the document; "virtually zero runtime", so nothing checks that the answer is what the document said. Effect 4.2.2: `HttpApiClient.make(Api)` derives a client from an API value, declared errors decoded into the error type; the module is marked unstable.
- **Rust: progenitor**, a client generated from an OpenAPI 3.0 document: a method per operation, `Result<ResponseValue<T>, Error<E>>` with the document's error type, and "`Streams` for paginated interfaces"; it can also write the mock for tests.
- **OCaml, PureScript, Roc, Koka, Idris, Zod-style clients:** not surveyed properly (§7).

### 1.6 Two facts about real APIs

- Stripe counts "adding new properties to existing API responses" as a change that doesn't break callers, and an older version of the same page says a webhook listener "should gracefully handle unfamiliar event types" (the second by search, not read on the page). So a reader of an outside API must skip fields it doesn't know and survive a tag it doesn't know.
- GitHub pages its lists by a `link` header: `<https://api.github.com/repositories/1300192/issues?page=4>; rel="next"`. Others use a cursor in the body. A client needs both.

## 2. The designs that really differ

| Design | Who | The compiler catches | Fails only when run | Costs | Right for |
|---|---|---|---|---|---|
| **A. A request as a value, with its reader** | sttp, req, Elm, Unison, http4s | the answer's type at the call; in req, a body on a GET or a token over http | a wrong path or parameter name; the API changing | nothing to learn; each call restates its path | a few calls to an API that isn't yours |
| **B. The API described once** (value: tapir, zio-http, Effect; type: servant) | | both sides agree, where you own both; the document can't drift | the other side being built from an older description | a second vocabulary; as a type, hard errors and slow builds (servant) | APIs you serve; and as a client's list of calls, with a fake for tests made from the same list |
| **C. A domain ability, a handler into HTTP** | Unison (the shape), ours | the program can't reach the network except through the handler; tests swap it | the handler's own mistakes | an ability and a handler a service called | every program that calls out, on top of A or B |
| **D. Generated** from a document (progenitor, smithy4s, openapi-fetch) or a sample (F#) | | everything the document says | everything the document gets wrong; with no run-time check (openapi-fetch), silently | a tool, and its output to keep in step | big APIs with a good document |

A and B aren't rivals: tapir's client *is* an sttp request. C sits over either. D writes A or B for you. Values beat types for B: the same checking with ordinary error messages, and routes as a list of values is already ours (D4178).

## 3. Our design, read again

Read after the survey: the page, the full design, the probe (SW-7855), chapters 12 and 13, `std/Http`, `std/Json`.

**Keep.**

- *The ability with one operation*, `Http.Client.send`. It is Unison's `tryRequest` to the letter, reached independently, and sttp's "nothing is sent until a backend is given".
- *The domain ability in front.* A type that says "this handler asks about zones and does nothing else on the network" is something of ours and of Unison's; I found it in none of the others.
- *A sum for what went wrong*, which a `match` must cover. Elm's five cases are the nearest; sttp and servant leave connection failures out of the type. Ours also separates "not sent" from "sent, no answer", which only sttp's documentation, not its types, does.
- *A time limit that can't be left out.*
- *The fake is the other side's routes, in memory.* http4s's `Client.fromHttpApp` is the same trick and is how its users test.
- *No retries at first.*

**Change.**

1. *A refusal keeps the body.* `Refused (status) (code: Option Text)` reads the refusal as *our* `ApiError`. Somebody else's 422 has their shape, and task 2 needs it as a type. Make it `Refused (response: Http.Response)`, with `response.json Invalid` to read it (in [tasks.sw](typed-http-client/tasks.sw), `openIssue`), and keep a helper for our own `code`. With `Endpoint`, the refusal's type goes in the endpoint, as tapir's `E` and zio-http's `outError` do.
2. *`Misread` says which call.* The JSON reader already says the field and what was there; the call should add the address, as `/repos/wort?fields=brief: owner: expected an object, found "ada"` (run today). Worth adding: the status, and the first 200 or so characters of the body, since "found `<`" usually means a proxy's HTML page.
3. *An origin may have a path in front* (`https://api.example.com/v2`): `Http.Origin` is "No path" today.
4. *A token is a handler*, not a header written at each call or a "header hole, later". `Client.signedIn` takes over `send`, adds the header and sends on; on a 401 it asks for a new token and sends once more. 12 lines, runs today, and no call inside it can forget the token. The sample has a hole that std's mustn't have: where the token isn't a legal header value (a stray line break from an environment variable), `signed` sends the request without it. That must be a failure, and a token must go only to the origin it was given for. This is sttp's backend wrapper and http4s's middleware, and needed nothing new in the language.
5. *Paging is a library function*: follow the cursor or the `link` header, at most so many pages. It needs a reader for `link` headers.
6. *https moves to the front* (below).

**Drop.**

- *The assumption that the other side is one of ours*: `Refused`'s `code`, and "every refusal has one body" as what the typed call relies on.
- *The header hole* as the way to send a token (the page's table, "later"): the handler is better.

**The two open questions.**

- *D4228, https.* The survey doesn't change the answer (yes) or bear on which library; it changes the weight. Every API in §1.6 is https only, and without it the client can call nothing public. Unison's own first example fetches an `https://` page; Lean's community client gets TLS by running `curl`, which D4168 rules out for us. So it is the gate for Matt's question, not a side lane.
- *D4229, one definition for both sides.* Still yes, and for a second reason the earlier design didn't have. For an API that isn't yours there is no second side to keep in step, but the same value gives the test its fake: `Route.serving endpoint fakeAnswer`, on the very path the call prints. And it is where the survey converges: tapir, zio-http, Effect and smithy4s all describe an endpoint as a value carrying input, answer *and error*. One change: carry the refusal's type too.

**A thing the brief assumed that isn't so.** "Lenient about unknown fields though our own services are strict": the `@[json]` reader already skips keys the type doesn't have, for everybody (`docs/syntax.md`; run in [untidy.sw](typed-http-client/untidy.sw)). The strict part of our services is the HTTP reader, not the JSON one. I would leave it: one reader, lenient about extra keys, strict about everything else.

## 4. The five tasks in Stitchwort

**Today**, on the stand-in (`Client`, `Problem`, `call`: 30 lines that would be std's), with batch 72: [tasks.sw](typed-http-client/tasks.sw), 5 tests pass.

| Task | Today | Wanted |
|---|---|---|
| 1. GET into a record | `call Get Tracker.repo (name, Some "brief") Repo`; renamed, nested and optional fields by `@[json]` | the same, in std; an origin |
| 2. 201 or 422 | 14 lines: match `Refused response`, read `response.json Invalid` | `Tracker.open.call origin (name, draft)` giving `Result Issue (Http.Problem Invalid)`, the 422's type from the endpoint |
| 3. Untidy JSON | below | below |
| 4. Token, renewed | `Client.signedIn`, 12 lines, tested against a fake that answers 401 to the old token | in std, with `Tokens` handlers for an environment variable and for a refresh call |
| 5. No network | `Client.answeredBy Tracker.fake.answer`: routes on the calls' own paths | `Http.Client.answeredBy`, `failing`, and a handler that plays back recorded answers |

One snag met: a header whose value is made at run time can't use `request.withHeader` (its text is checked when compiled); `Http.Header.parse` does it and gives an `Option`. A `Http.Request.withBearer (token: Secret)` would be the one-liner, and keeps the token a `Secret`.

**Task 3, with `@[json]` as it is** ([untidy.sw](typed-http-client/untidy.sw)):

```
@[json, json.tag "type"]
type Source =
  | @[json.name "card"] Card (last4: Text)
  | @[json.name "bank_account"] Bank (@[json.name "bank_name"] bankName: Text)

@[json]
type Charge = {
  id: Text,
  @[json.text] amount: Nat,                          -- "1250"
  @[json.name "created_at"] createdAt: Instant,      -- "2026-12-24T14:08:01Z", or with an offset
  description: Option Text,                          -- null, or not there
  source: Source
}
```

Read today: the union by its tag, the date, the quoted number, `null` and missing alike, and keys we don't know (`livemode`, `brand`) skipped. What a wrong answer says, each run:

```
data[0].amount: expected a whole number in quotes, found 1250
data[0].source.type: no case "wallet": expected "card" or "bank_account"
data[0].amount: expected a whole number in quotes, found "12.50"
data: expected a list, found {"id":7}
line 1, column 1: expected a value, found '<'
```

That is the path, what was wanted and what was there: as good as Elm's and Unison's, from a mark and no decoder.

**What is missing in std for it**, most pressing first:

1. **A plain-text enum.** `type Status = | Paid | Open` is written `{"tag":"Paid"}`, and `"status":"paid"` gives `status: expected an object, found "paid"` ([enum.sw](typed-http-client/enum.sw)). Nearly every outside API has such a field. Question 2.
2. **A tag we don't know.** `no case "wallet"` fails the whole page of charges. Wanted: a marked catch-all, `| @[json.other] Unknown (tag: Text)`, read for any tag the type lacks (and never written by our own services).
3. **A number that comes quoted or not.** `@[json.text]` refuses `1250`; a plain field refuses `"1250"`. Wanted: a reading that takes either and writes one.
4. **Decimals as text**, `"12.50"`: I found no decimal type with a codec (a grep, not a study).
5. **A piece of the body in the error**, and the status (§3, change 2).
6. **Names for a whole type**: `@[json.name]` on each field is noise when every key is `snake_case`; a mark on the type would say it once. aeson's `fieldLabelModifier` is this.
7. **Only the first mismatch is reported.** Fine for a service; for exploring a new API, all of them would help. Low.
8. **A date as a number of seconds**: by a hand codec today (`Json.Codec.formatted` is for text).
9. **The `link` header's next page**: nothing reads it.

Not missing, though I expected them to be: unknown keys, `null` against missing, offsets in dates, the error's path.

## 5. What could be proved, and whether it is worth it

| Statement | What we have | Worth it? |
|---|---|---|
| Reading undoes writing, for a type's JSON | `Json.IsFaithful T` gives `Json.decodeText (Json.encodeText x) = Ok x`, three checks by `byComputing` a type. **Free today.** Nobody surveyed has it: autodocodec tests it, Lean doesn't state it | yes, already there |
| A call against a fake serving the same endpoint gets back what the fake answered | std has files of laws for paths and the reader (`RouteLaws.sw`, `RecordPathLaws.sw`, `ReaderLaw.sw`; I read their names, not their statements) and the codec.s round trip. One theorem in std joining them, once | yes: it is what makes "the test's fake is faithful" a fact. About 45 min, with `Endpoint` |
| Every request sent carries the token | for the function, `(signed request token).headers.get "authorization" = Some …` is a few lines. For "every `send` under `signedIn`", a statement about a handler, as [any-answer.sw](http-client/any-answer.sw) makes about every answer | the function's, yes, free; the handler's, once in std if it comes easily. The type already says the program can only reach the network through the handler |
| Paging reads every page once, in order, and stops | against a pure model of a paged list, an induction; stopping is by construction (the `most` bound). Once, for std's paging function, not per API | yes, once: about 30 min |
| Nothing is sent twice | a call inside a transaction already doesn't compile; no retries. `signedIn` sends a second time only after a 401, which by convention means nothing was done | as a test. That a 401 did nothing can't be proved |
| The outside API answers as our types say | nothing can | no. The cure is recorded answers in tests, and, with the generator, their document |

The honest summary for an outside API: the proofs cover our half (what we write, what we would read, what our handlers do with any answer). The other half is a promise somebody else makes.

## 6. Recommendation, and the stages

Keep the December design. Aim it at outside APIs by fixing JSON first, since that is where a newcomer calling a real API would be stopped today, and by treating https as the gate. Stages, in agent time, each a lane:

1. **`@[json]` for outside JSON** (45 min): plain-text enums (question 2), `@[json.other]`, a number quoted or not. No network. Then the smaller ones as they bite: names for a whole type, decimals, seconds (30 min together).
2. **The client's first lane**, as designed and without a network (45 min): `Http.Client`, `Http.Problem` with change 1 and 2, `call`, `answeredBy`, `failing`, `signedIn` with `Request.withBearer`, `pages`. [tasks.sw](typed-http-client/tasks.sw) is its acceptance test.
3. **https** (D4228; the page's own figures: 45 min to measure, 1 to 2 h to build). Can start beside 1 and 2: it touches other code.
4. **The client over the real network** (80 min in two lanes, the page's figures).
5. **`Endpoint`** with the refusal's type, and the law of §5's second row (40 + 45 min).
6. **A guide chapter**: call one real public API, tested on recorded answers (40 min).
7. **Later: the generator** (question 3).

Stages 1 and 2 give Matt's question its answer in under two hours with no decision needed but question 2; everything after stage 2 waits on D4228.

## 7. What I couldn't verify

- Unison: what `client.test` offers; how its users test client code by convention; Unison Cloud's current documentation (only the April 2023 post); any handler that adds a header to all calls.
- sttp: the retries page (404 at the address tried), the stub backend's constructor name, the names of `ResponseException`'s cases beyond `DeserializationException`; default time limits are quoted from the earlier design's reading of 24 December, not re-read.
- tapir: a full endpoint definition (the basics page showed the types, not the example). smithy4s: how errors are typed. zio-json, jsoniter-scala beyond `JsonCodecMaker.make`: not looked at.
- servant: the records-of-routes cookbook page (404); complaints about type errors rest on one 2021 thread and servant's own custom-errors module, nothing measured. wreq, http-client: not looked at. aeson: message wording from its test suite via a search, not from 2.3.3.0 run.
- Lean: whether a client is planned for `Std.Http` (a 2025 forum thread says work was under way; nothing from 2026 found). "No proofs" means I found none, not that none exist.
- Elm: the messages' leaf wording ("Expecting …") comes from the decoders and wasn't seen. Effect: only the v4 reference page; per-endpoint error types not shown there.
- OCaml (cohttp, a newer `requests`), PureScript (affjax; yoga-json), Roc, Koka, Idris, Zod-style clients: one search between them, which found names only. Reqwest: the earlier design read it; not re-read.
- Ours: a decimal type with a codec (a grep only). Whether a theorem about "every `send` under a handler" goes through as easily as `any-answer.sw` suggests: not tried.

## 8. Questions for Matt

*Orchestrator's note, 26 December:* on the decisions page, Q2 is D4241, and the two new marks of §4 (a case for unknown tags; a number quoted or not) are D4242, since a new mark is Matt's to decide. Q1 is sequencing and settled as recommended, an outside API first; Q3 waits until one real API has been called by hand. D4228 and D4229 are still open and now say what this survey adds. §3's "one reader, lenient about extra keys" is about JSON a program reads from elsewhere; whether a service refuses unknown fields in *requests* is D4236, also open.

**Q1. Which comes first: an outside API, or our own services?**
*Problem:* the December plan's first stage is plain `http://` between two of our own services, with https as a side lane. An outside API needs https before anything, and JSON fixes our own services never needed.
*Change:* stages 1 and 2 above first (no network, useful either way), then https, then the network client; the guide's first client chapter calls a real public API on recorded answers, and the service-to-service chapter follows.
*Effect:* the first thing a newcomer can do is the common thing (call somebody's API); calls between our own services arrive about two hours of agent time later than they would have.
**Recommend: outside first.** If no: the December order, and stage 1 waits until an outside API is wanted.

**Q2. Should a type whose constructors have no fields be plain text in JSON?**
*Problem:* `type Status = | Paid | Open` is written `{"tag":"Paid"}`. Outside APIs, and OpenAPI's own `enum`, write `"paid"`, which we refuse. Today every such field of an outside API needs a codec by hand.
*Change:* such a type is written and read as its name (or its `@[json.name]`), `"paid"`, for everybody, our own services included. A type with any field in any constructor stays an object with a tag.
*Effect:* outside enums read with no code; our own services' JSON reads as other people's does. The stored form of such values changes, which by the standing rule doesn't count.
**Recommend: yes, for everybody.** If no: a mark, `@[json.plain]`, on the types that want it, and our own services keep the object.

**Q3. A tool that writes a client from an API's OpenAPI document?**
*Problem:* a big API has hundreds of types and calls; writing them by hand is days and drifts. Most real APIs publish a document. Rust (progenitor), Scala (smithy4s) and TypeScript all generate from it.
*Change:* `stitchwort client api.json` writes ordinary source: `@[json]` types and a list of endpoints, to be read, edited and committed. A tool that prints source, so no macros (D4169) and nothing at compile time; we already write such documents from routes, so the vocabulary is there.
*Effect:* a client for a documented API in minutes, with run-time checking that openapi-fetch lacks. Cost: 2 to 3 hours of agent time as a guess, and it is only as good as stages 1, 2 and 5, which it prints.
**Recommend: yes, but after stage 5**, and after the guide's chapter has called one real API by hand, so the generator prints code we already like. If no: by hand, which is fine for the few calls most services make.

## 9. Sources

All read on 26 December 2026.

- Unison: the `@unison/http` and `@unison/json` READMEs and definitions through Unison Share's API (`api.unison-lang.org/users/unison/projects/http/releases/16.1.0/readme`, `…/definitions/by-name/client.Http`, `…/projects/json/releases/1.4.2/readme`); [Unison services preview](https://www.unison-lang.org/blog/unison-services-preview/) (14 April 2023); [cloud teaser](https://unison-lang.org/blog/cloud-teaser/).
- sttp: [index](https://sttp.softwaremill.com/en/latest/), [JSON](https://sttp.softwaremill.com/en/latest/other/json.html), [stub backend](https://sttp.softwaremill.com/en/latest/testing/stub.html), [authentication](https://sttp.softwaremill.com/en/latest/requests/authentication.html), [custom backends](https://sttp.softwaremill.com/en/latest/backends/wrappers/custom.html).
- tapir: [sttp client interpreter](https://tapir.softwaremill.com/en/latest/client/sttp.html), [endpoint basics](https://tapir.softwaremill.com/en/latest/endpoint/basics.html).
- http4s: [client guide](https://http4s.org/v0.23/docs/client.html), [Client.scala](https://github.com/http4s/http4s/blob/series/0.23/client/shared/src/main/scala/org/http4s/client/Client.scala).
- zio-http: [endpoint reference](https://ziohttp.com/reference/endpoint/). smithy4s: [quickstart](https://disneystreaming.github.io/smithy4s/docs/overview/quickstart/). circe: [custom codecs](https://circe.io/circe/codecs/custom-codecs.html).
- servant: [client tutorial](https://docs.servant.dev/en/latest/tutorial/Client.html), [servant-client on Hackage](https://hackage.haskell.org/package/servant-client), [NamedRoutes](https://hackage-content.haskell.org/package/servant-0.20.3.0/docs/Servant-API-NamedRoutes.html), [TypeErrors](https://hackage.haskell.org/package/servant/docs/src/Servant.API.TypeErrors.html), the [2021 thread](https://r.enesgenc.dev/r/haskell/comments/lqkgj3/saw_a_tweet_about_haskellservant_being_replaced/goh5g76/?context=3).
- req: [Network.HTTP.Req 4.0.1](https://hackage-content.haskell.org/package/req-4.0.1/docs/Network-HTTP-Req.html). aeson: [Data.Aeson 2.3.3.0](https://hackage-content.haskell.org/package/aeson-2.3.3.0/docs/Data-Aeson.html), its [ErrorMessages tests](https://sources.debian.org/src/haskell-aeson/2.2.3.0-4/tests/ErrorMessages.hs), [a thread on its error paths](https://discourse.haskell.org/t/good-error-messages-when-parsing-json/7247). autodocodec: [Hackage](https://hackage.haskell.org/package/autodocodec), [README](https://github.com/NorfairKing/autodocodec#readme).
- Lean: [Std.Http](https://lean-lang.org/doc/api/Std/Http.html), [reference manual](https://lean-lang.org/doc/reference/latest/), [FromToJson/Basic.lean](https://github.com/leanprover/lean4/blob/master/src/Lean/Data/Json/FromToJson/Basic.lean), [hargup/http-client](https://reservoir.lean-lang.org/@hargup/http-client).
- Elm: [Http.elm](https://github.com/elm/http/blob/master/src/Http.elm), [Json/Decode.elm](https://github.com/elm/json/blob/master/src/Json/Decode.elm). Gleam: [gleam/dynamic/decode](https://gleam-stdlib.hexdocs.pm/gleam/dynamic/decode.html). F#: [JsonProvider](https://fsprojects.github.io/FSharp.Data/library/JsonProvider.html).
- TypeScript: [openapi-fetch](https://openapi-ts.dev/openapi-fetch/), [Effect HttpApiClient](https://effect.website/docs/v4/api/effect/unstable/httpapi/HttpApiClient). Rust: [progenitor](https://github.com/oxidecomputer/progenitor).
- Real APIs: [Stripe, API upgrades](https://docs.stripe.com/upgrades), [GitHub, pagination](https://docs.github.com/en/rest/using-the-rest-api/using-pagination-in-the-rest-api).
- Ours: [http-client-page.md](http-client-page.md), [http-client.md](http-client.md), [the probe](../reviews/SW-7855-http-client-probe.md), `docs/syntax.md` ("Marks"), `crates/elab/src/std/Http`, `crates/elab/src/std/Json`.
