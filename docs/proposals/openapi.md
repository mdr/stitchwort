# An OpenAPI document from `routes`

**Status:** a paper, 24 December 2026. Step 1 of §3 is built (SW-7825:
`Http.OpenApi.document` in `std/Http/OpenApi.sw`); the rest is not. Labels:
**[run]** run for this paper with the batch 12 compiler and main's std;
**[read]** read in the repo; **[web]** read on the page linked.

## 0. The answer

Yes, nearly. A function of about 150 lines over `Http.Routes` and
`Described.Shape`, written in a probe with no change to std, produces an
OpenAPI 3.1 document for the guide's quotes service that a validator
accepts **[run]**. From `routes` alone it gets the addresses, the methods,
the path parameters and the library's own refusals. It does not get the
bodies' schemas, the answers or the handlers' refusals: for those the
probe is handed the shapes and a table by hand.

Two of the gaps cost the author nothing and about twenty lines of std: a
route keeps the *name* of its body's type where it could keep the shape.
The answer's type needs a second way to write a route, which makes the
guide's routes shorter. Refusals and words need the author to write them
down. Rules such as `1 ≤ grams` need the mark to do more, and are last.

The probe is [openapi/openapi.sw.txt](openapi/openapi.sw.txt): the guide's
service unchanged, then the generator. Its two outputs are
[openapi/quotes-from-routes-alone.json](openapi/quotes-from-routes-alone.json)
and [openapi/quotes-with-answers.json](openapi/quotes-with-answers.json).

## 1. What a function gets today

The author's call, with everything a route doesn't carry given by hand:

```
OpenApi.document "Quotes" "1" routes
  (bodies := [Json.shapeOf Ask, Json.shapeOf Quote, Json.shapeOf ZoneRate])
  (answers := [
    { line = "POST /quotes body: Ask", status = "200", shape = Json.shapeOf Quote,
      refusals = [("422", "weight_refused: a parcel weighs between 1 g and 30 kg. …")] },
    { line = "GET /zones/{id: Nat}", status = "200", shape = Json.shapeOf ZoneRate,
      refusals = [("404", "no_such_zone: zones are numbered 1 to 3.")] }
  ])
```

What it prints, cut down (the whole document is 179 lines) **[run]**:

```
openapi: 3.1.0
info: { title: Quotes, version: "1" }
paths:
  /quotes:
    post:
      operationId: "POST /quotes body: Ask"
      requestBody: { required: true, content: { application/json: { schema: { $ref: "#/components/schemas/Ask" } } } }
      responses:
        "200": the answer, a Quote              # by hand
        "422": weight_refused, no_delivery      # by hand
        "400": bad_body, an ApiError            # from the route: it reads a body
        default: an ApiError
  /zones/{id}:
    get:
      parameters: [{ name: id, in: path, required: true, schema: { type: integer, minimum: 0 } }]
      responses: { "200": a ZoneRate, "404": no_such_zone, default: an ApiError }   # first two by hand
components:
  schemas:
    ApiError: { type: object, properties: { code: string, message: string, details: {} }, required: [code, message] }
    Ask:      { type: object, properties: { postcode: string, grams: { type: integer, minimum: 0, maximum: 9007199254740991 } }, required: [postcode, grams] }
    Quote:    { type: object, properties: { pence: { type: integer, minimum: 0 } }, required: [pence] }
    ZoneRate: { type: object, properties: { name: string, pencePer100g: { type: integer, minimum: 0 } }, required: [name, pencePer100g] }
```

With `bodies` and `answers` left out, the paths are the same less the
by-hand lines, and `components` holds only `ApiError`: the request body is
a reference to an `Ask` that isn't there.

What each piece comes from **[read]**:

| In the document | From |
|---|---|
| address, method, path and query parameters' names | `Http.Route`'s `method`, `shape`, `query` |
| a parameter's schema | the hole's `kind`, a text: `"Nat"` is known, any other (`"ParcelId"`) falls back to string |
| the request body's reference | `Http.Route.body`, the type's name as text |
| a schema for a marked type | `Described.Shape`: records, unions with their tag, options, lists, maps, self-reference |
| SafeNat's bound | already there: `SNat Bounded` is `maximum: 9007199254740991`; `@[json.digits]` is an integer with no maximum; `@[json.text]` a string with a digits pattern |
| 400 on a route with a body or a query, and `ApiError` | the library's own behaviour, written into the generator |

The generator needed nothing new from the language. Two things to know
when it moves to std: a recursion through a field must take the field
apart in the pattern (`[{ name = _, shape, default = _ }, ..rest]`), as
`Json.outlineOfFields` does, or it is `E-TERMINATION`; and a program can't
add `Route.json` to `Http.Route`'s namespace, so anything of that kind is
std's to add.

## 2. What can't be known, and the smallest change for each

| Missing | Why | Smallest change | Costs the author |
|---|---|---|---|
| **The request body's schema** | `Http.Path.ofBody` has `Json.shapeOf a` in hand and keeps `Http.Hole.bodyKind` of it, a name | `Path.bodyKind` and `Route.body` hold the `Described.Shape`; the listing takes the name from it | nothing |
| **A hole's schema** | `Http.Hole` has `kind: Text` | `Http.Hole` gains `shape: Described.Shape`: `Hole.nat` is `SNat Digits`, `Hole.text` is `SText`, `.as` and `.refine` keep what is under them | nothing |
| **The answer's type** | a handler gives an `Http.Response`; `Http.ok (quote ask)` has turned the `Quote` to bytes before the route sees it | a second maker in std whose handler gives the value, and which keeps the shape and the status: `Route.json Post (Path.from "quotes" \|> .body Ask) quote`. Tried in the probe as `routeJson`: it checks, and answers as today's route does **[run]** | less than today: `(ask => Http.ok (quote ask))` becomes `quote`. A handler that builds its own `Response` keeps `Route.on`, and its answer is undescribed |
| **A handler's refusals** | `Http.refuse Status.unprocessable "weight_refused" "…"` is a call inside the handler; a function can't read a function, and there are no macros (D4169) | a refusal becomes a value, `def weightRefused: Http.Refusal := …`, thrown with `Http.refuseAs weightRefused` and listed on the route, `\|> .refuses [weightRefused, noDelivery]` | each refusal named once and listed once. Nothing checks the list against the handler |
| **Words for a route** | a route has no field for them | `Route` gains `about: Text := ""`, set by `\|> .about "Prices a parcel."` | a line a route, when wanted |
| **Words for a type and its fields** | the `--\|` docs aren't in `Described.Shape` | `@[json]` copies a type's and a field's doc into the shape | nothing: the docs are already written. Costs us a compiler change and every marked type's hash |
| **Rules as `minimum`** | in the guide's service the rule isn't on `Ask` at all: `grams` is a `SafeNat`, and `Weight.parse` in the handler refuses with a 422. Where a marked type does carry `ok: 0 < grams ∧ grams ≤ 30000`, the proposition is checked again on reading (`fromData`) but is a term, not data: the shape has no trace of it | `@[json]` recognises a proof field that bounds one numeric field by literals and records `AtLeast`/`AtMost` on that field's entry; any other rule goes in as its text | the rule must live in a marked type, not the handler; for the guide's service that also moves the refusal from 422 `weight_refused` to 400 `bad_body` |
| **An operation's name** | routes are values in a list; a value has no name | derive it: `postQuotes`, `getZonesById`. The probe uses the listing's line, which is unique but ugly | nothing |

Not gaps: the title and version are arguments; `HEAD` beside `GET`, 404
and 405 are the same for every service and belong in a sentence of the
document's description, not on each operation.

## 3. What I'd do, in order, and what I'd leave out

1. **Shapes on the route and the hole, and `Http.OpenApi.document` in
   std.** The first two rows and the probe's generator. Requests are then
   fully described by one call, with no cost to any author.
2. **`Route.json`.** Answers described, and the guide's routes get
   shorter. This changes how the guide's service is written, so it is
   Matt's (question 1).
3. **`.about`, and derived operation names.** Small.
4. **Refusals as listed values.** Worth having only with a check: a test
   helper that says whether an answer's status and code are among the
   route's listed ones (`routes.undeclared request`), so the ordinary
   "each way of going wrong" test keeps the list honest.
5. **Docs and bounds through the mark.** Last: it is compiler work, and
   the bounds need their own short design (which propositions, and what
   the refusal's status is).

Left out: serving the document at an address (D4181 is open, and this is
a function the author calls: `Route.fixed Get (Path.from "openapi.json")
(() => …)` is one line if they want it); a documentation page; YAML;
examples; security schemes, until sign-in is designed; client generation;
and a typed refusal for each route. That last is what Tapir has, and it
would need each route to have its own row, which a list of routes sharing
one `e` doesn't allow and D4186 rules out as a type argument.

What the others ask of the author **[web]**:

| | Answer's type | Refusals | Words | Rules |
|---|---|---|---|---|
| FastAPI | the handler's return annotation, or `response_model=` on the decorator ([response model](https://fastapi.tiangolo.com/tutorial/response-model/)) | listed by hand, `responses={404: {"model": Message}}`, and returned by hand; nothing ties the list to the code ([additional responses](https://fastapi.tiangolo.com/advanced/additional-responses/)) | not looked up | `Path(gt=0, le=1000)` in the parameter's annotation ([numeric validations](https://fastapi.tiangolo.com/tutorial/path-params-numeric-validations/)) |
| Tapir | a type parameter of the endpoint, `Endpoint[A, I, E, O, R]`, set by `.out(…)` ([basics](https://tapir.softwaremill.com/en/latest/endpoint/basics.html)) | `E`, set by `.errorOut(…)`: typed and checked | `.name`, `.description` on the endpoint | `.validate(Validator.min(0))`; "validation rules added using the built-in validators are translated to OpenAPI documentation" ([validation](https://tapir.softwaremill.com/en/latest/endpoint/validation.html)) |
| Servant | in the API type; `toOpenApi (Proxy :: Proxy MyAPI)` with a `ToSchema` instance for each type ([servant-openapi3](https://hackage.haskell.org/package/servant-openapi3/docs/Servant-OpenApi.html)) | only "400 and/or 404 responses" for some parameters; the rest by editing the result | lenses on the generated value: it "lacks some information it can't get from a servant API" | by editing the result |

All three learn the answer from the handler's type, which is step 2.
Tapir generates with one call over a list of endpoints,
`OpenAPIDocsInterpreter().toOpenAPI(List(…), "My Bookshop", "1.0")`
([docs](https://tapir.softwaremill.com/en/latest/docs/openapi.html)): the
same shape as the call here. Servant's package targets OpenAPI 3.0;
Tapir's page shows how to ask for 3.0.3 and doesn't name its default.
Not verified: that FastAPI's `gt`/`le` reach its OpenAPI output (the page
read calls them validations and doesn't say), and whether FastAPI
documents an `HTTPException` (its errors page doesn't mention OpenAPI).

## 4. Does it pass a validator?

Yes, both documents **[run]**: `nix run
nixpkgs#python3Packages.openapi-spec-validator -- FILE` (version 0.8.4)
prints `OK` for each, on this machine with nothing sent anywhere. It is a
weak pass: the routes-alone document refers to a schema `Ask` that it
doesn't define, and is `OK` too, so this validator checks the document's
form and not that its references resolve. The generator must therefore
have its own test that every reference it writes is defined. OpenAPI 3.1
itself asks little: `openapi` and `info`, at least one of `paths`,
`components` or `webhooks`, a responses object with at least one code,
and an `operationId` "unique among all operations"
([spec 3.1.0](https://spec.openapis.org/oas/v3.1.0.html)).

## 5. Questions that are Matt's

1. **A route whose handler gives back a value.** The answer's type can
   reach the document only if the route sees it. Add `Route.json` beside
   `Route.on`, and write the guide's service with it? *Recommend yes:* it
   is what all three others do, and the guide's two routes become `Route.json
   Post (…) quote` and `Route.json Get Paths.zone zoneRate`. Without it,
   answers are given by hand or left out, and step 2 isn't built.
2. **Refusals: listed by the author, or left out of the document?**
   Listing costs the author a value and a list entry for each, checked
   only by a test. *Recommend listing, with the test helper, after steps 1
   to 3 are in use.* Left out, a client learns the statuses from the
   service's own tests or by trying.

## 6. Not done

- The generator handles unions, options, maps and self-reference, but the
  quotes service has none, so those branches were not run.
- An option whose item may itself be null is written by the codec as
  `[x]` **[read]**; the probe's schema for it is the plain `anyOf` and so
  wrong for that case.
- No second validator, and no client generator fed the document.
