# How routes are written (SW-7674)

**Status:** a design paper, 23 December 2026 (Fable). Nothing here is built
into the library; the samples in [routing/](routing/) run with tonight's
compiler. Decided before it: routes are a list of values, "something that's
more reifiable than a match expression" (D4178), and HTTP is read strictly
(D4179). Open: what a route looks like. [http.md](http.md) §5 proposed
`Route.on Get (Path.root |> .at "parcels" |> .hole ParcelId.hole) (id request => …)`;
this paper treats that as one candidate among four and compares 21 routing
libraries to choose.

**Read with [first-service.md](first-service.md)** (SW-7711, 23 Dec 2026),
which set the service papers side by side. Where they differed, the first
version takes one spelling; these are the orchestrator's choices for the first
version, easy to change, and not decisions of Matt's. Whether logging and
sign-in belong to the framework is undecided (D4181). A route's handler
carries a row: `Http.Routes e` is `List (Route (Request → {e} Response))`,
where the samples have `Request → Response`. `Routes.respond`'s own answers
(400 for a body or query that doesn't read, 404, 405) become thrown
`ApiError`s, so every refusal has one body. Two findings for whoever builds
D4183's answer (first-service.md §2): every route begins `Path.root |>`, which
`Path.at "quotes"` could replace; and each handler is handed a `Request` that
most don't use, so a handler should get it only when it asks.

Labels: **[run]** I ran it today (samples and their tests in
[routing/](routing/)); **[web]** from a primary page (official docs, source,
README) read on 23 December 2026 through agents that summarise pages, linked
in §2, so quotations should be checked before they are copied on; **[guess]**
a design claim with nothing run behind it. Other languages' code in §2 is
adapted from their documentation and was not compiled.

**Built** (SW-7707, 23 Dec 2026): candidate A is in the library as
`Http.Routes` (`crates/elab/src/std/Http/Routes.sw`; guide chapter 8,
"Routes"), after D4183 ("pipes look nice, let's do them"). It differs from
§4.1's sample in four ways, each the builder's choice and easy to change.
A path's type is what its holes hold, `Path ParcelId` and `Path (ParcelId,
Nat)`, where the sample has `Path (ParcelId → h) h`; so a handler of two
holes takes a pair, a link is `Paths.event.link (ParcelId 7, 2)`, and a
path with no holes is its own type, `Http.FixedPath`, with `Route.fixed`.
The reason is the handler's row: a handler `ParcelId → {Throw ApiError}
Response` is not `ParcelId → h` for any type `h`, so the curried form can
only drop the trailing `Request` by putting a row on every hole's arrow. A
path starts `Path.from "parcels"`, since `Path.at` can't be both the starter
and the method. A handler gets the request by asking: `path |> .request`.
And `Http.Routes e` fixes `Throw ApiError` and `Fail` in every handler's
row with `e` the rest, since a row can't be written as a type's argument
(`Http.Routes {Throw ApiError}` doesn't parse). The mistakes of §4.1 and
their messages as built are in
[routing/mistakes/std-routes-messages.txt](routing/mistakes/std-routes-messages.txt).
`_h` is gone; `_e` has taken its place in two of them.

## 0. The page that stands alone

**The problem.** A service has to say which function answers which address.
D4178 says that is a list of values, so that the same list can answer 405
with the right `Allow`, print itself as documentation, and later make a
client. What isn't settled is how one route is written, and four things hang
on it: whether a link to an address is printed from the same value that
reads it (so links can't go stale), whether holes are arguments in order or
fields by name, whether the query and the body are declared in the route or
dug out by the handler, and what the compiler says when the handler doesn't
fit.

**The candidates.** The same nine routes, each candidate run against the same
eleven requests with the same answers **[run: 18 tests]**. The handlers are
identical plain functions (`Handlers.show: ParcelId → Request → Response`).
All four produce the same underlying `Route` value, so listing, 405, nesting
and the unreachable-route check are shared code, not part of the choice.

**A. Pipes** (http.md's proposal, with links, query and body added). A path
is a named value; its type lists the holes in order.

```
def Paths.parcels: Path h h := Path.root |> .at "parcels"
def Paths.search: Path (Option Status → h) h := Paths.parcels |> .query Status.hole
def Paths.blank: Path h h := Paths.parcels |> .at "new"
def Paths.parcel: Path (ParcelId → h) h := Paths.parcels |> .hole ParcelId.hole
def Paths.event: Path (ParcelId → Nat → h) h := Paths.parcel |> .at "events" |> .hole (Hole.nat "seq")
def Paths.refund: Path (ParcelId → h) h := Paths.parcel |> .at "refund"

def admin: List (Route (UserId → Request → Response)) := [
  Route.on Get Paths.parcelsOf (user admin => Handlers.parcelsOf admin user),
  Route.on Post Paths.refund (id admin => Handlers.refund admin id)
]

def routes: List (Route (Request → Response)) := [
  Route.on Post (Paths.quotes |> Booking.body) Handlers.quote,
  Route.on Post (Paths.parcels |> Booking.body) Handlers.book,
  Route.on Get Paths.search Handlers.list,
  Route.on Get Paths.blank Handlers.blank,
  Route.on Get Paths.parcel Handlers.show,
  Route.on Get Paths.event Handlers.event,
  Route.on Delete Paths.parcel Handlers.cancel,
  ..Routes.under "admin" (Routes.behindSignIn admin)
]

Paths.event.link (ParcelId 7) 2        -- "/parcels/7/events/2"
Paths.search.link (Some Booked)        -- "/parcels?status=booked"
```

**B. Records.** An address is a record with a field per hole; handlers and
links name the holes.

```
type EventAt = { id: ParcelId, seq: Nat }

def Paths.event: Path EventAt EventAt :=
  Path.for ((id: ParcelId) (seq: Nat) => ({ id, seq }: EventAt))
    |> .at "parcels"
    |> .hole ParcelId.hole (.id)
    |> .at "events"
    |> .hole (Hole.nat "seq") (.seq)

def routes: List (Route (Request → Response)) := [
  Route.taking "Booking" Booking.read Post Paths.quotes (_ booking => Handlers.quote booking),
  Route.taking "Booking" Booking.read Post Paths.parcels (_ booking => Handlers.book booking),
  Route.on Get Paths.search (at => Handlers.list at.status),
  Route.on Get Paths.blank (_ => Handlers.blank),
  Route.on Get Paths.parcel (at => Handlers.show at.id),
  Route.on Get Paths.event (at => Handlers.event at.id at.seq),
  Route.on Delete Paths.parcel (at => Handlers.cancel at.id),
  ..Routes.under "admin" (Routes.behindSignIn admin)
]

Paths.event.link { id = ParcelId 7, seq = 2 }      -- "/parcels/7/events/2"
```

(Five record types and eight paths like `Paths.event` stand behind that
list; one is shown.)

**C. Checked text.** The address is text, as in Go and axum, and the
compiler reads it: the handler's type is computed from the text, with no
macro.

```
def routes: List (Route (Request → Response)) := [
  Route.on Post "/quotes" (taking Booking.read "Booking" Handlers.quote),
  Route.on Post "/parcels" (taking Booking.read "Booking" Handlers.book),
  Route.on Get "/parcels?status" listing,
  Route.on Get "/parcels/new" Handlers.blank,
  Route.on Get "/parcels/{id:Nat}" (id => Handlers.show (ParcelId id)),
  Route.on Get "/parcels/{id:Nat}/events/{seq:Nat}" (id seq => Handlers.event (ParcelId id) seq),
  Route.on Delete "/parcels/{id:Nat}" (id => Handlers.cancel (ParcelId id)),
  ..Routes.under "admin" (Routes.behindSignIn admin)
]

Link.to "/parcels/{id:Nat}/events/{seq:Nat}" 7 2   -- "/parcels/7/events/2"
```

**D. An address type** (Yesod, routing-duplex, ppx_deriving_router). Every
address is a constructor; a table says how each is written; the handlers are
one `match`, which the compiler checks is complete.

```
type Address =
  | Quotes | Parcels (status: Option Status) | Blank | Parcel (id: ParcelId)
  | Event (id: ParcelId) (seq: Nat) | ParcelsOf (user: UserId) | Refund (id: ParcelId)

def Address.table: List (Spot Address) := [
  Spot.of Paths.parcel (at => Parcel at.id) (match some | Parcel id => { id }),
  Spot.of Paths.event (at => Event at.id at.seq) (match some | Event id seq => { id, seq }),
  …                                                  -- five more, over candidate B's paths
]

def Address.handlers: Address → List (Method, Request → Response)
  | Quotes => [(Post, taking Booking.read "Booking" Handlers.quote)]
  | Parcels status => [(Get, Handlers.list status), (Post, taking Booking.read "Booking" Handlers.book)]
  | Blank => [(Get, Handlers.blank)]
  | Parcel id => [(Get, Handlers.show id), (Delete, Handlers.cancel id)]
  | Event id seq => [(Get, Handlers.event id seq)]
  | ParcelsOf user => [(Get, behindSignIn (admin => Handlers.parcelsOf admin user))]
  | Refund id => [(Post, behindSignIn (admin => Handlers.refund admin id))]

(Event (ParcelId 7) 2).link                          -- "/parcels/7/events/2"
```

**How they compare.** Every cell is **[run]** unless marked.

| | A. Pipes | B. Records | C. Checked text | D. Address type |
|---|---|---|---|---|
| Lines a service writes for the nine routes | 23: 9 for the paths, 14 for the two lists | 36: 5 types, 17 for the paths, 14 for the lists | 24: 14 for the lists, 10 for two helpers that read the query and body | 34 (the type, the table, the handlers, two helpers), over B's 22 |
| The mechanism, lines of library | 91 | 81 | 101 | 53, over B's |
| A hole's type | any type with a `Hole` (`ParcelId`, `Status`) | the same | `Nat` or `Text` only; the handler wraps (`ParcelId id`) | the same as B |
| Holes reach the handler | as arguments, in order | as a record's fields | as arguments, in order | as a constructor's fields |
| A link is printed from the value that reads | yes: `Paths.event.link (ParcelId 7) 2` | yes: `Paths.event.link { id = …, seq = … }` | yes, by repeating the text | yes: `(Event id seq).link`, if the table's two functions agree |
| Query and body in the listing | `GET /parcels ?status: Status`, `POST /parcels body: Booking` | the same | `?status` (no type); the body isn't there | no methods, query or body: paths only |
| Two same-typed holes swapped | compiles, wrong, at each use | compiles, wrong, once, in the path | compiles, wrong, at each use | compiles, wrong, once, in the table |
| A handler for every address | n/a | n/a | n/a | the compiler insists |
| Message for a handler that takes the wrong type | expected `ParcelId → _h`, but this has type `Text → Request → Response` | expected `Text`, but this has type `ParcelId` (at `at.id`) | expected `Nat`, but this has type `Text` | as B |
| Message for a handler with a hole too few | expected `ParcelId → Nat → _h`, but this has type `ParcelId → Request → Response` | `ParcelAt` has no field or function `seq`; its fields are `id` | expected: `Nat → Routing.Patterns.Asks (Pattern.asks "/parcels/…") (Request → Response)`, found: `Request → Response` | missing case: no arm matches `Label _` |
| Its worst message | the `_h` in the two above | a path with a hole missing: expected `Path EventAt EventAt`, but this has type `Path EventAt (Nat → EventAt)` | `{id:nat}` for `{id:Nat}`: expected `Nat`, but this has type `Request` | none bad; but a row forgotten from the table is silent |
| A general proof that a printed link reads back | not in this form (§5) | not in this form | proved, for every pattern | not in this form |

**What the 21 libraries say** (§1, §2). Three camps. Pattern-match or
string-pattern routers (wisp, http4s, Scotty, Dream, Giraffe, Go, axum, and
Unison's ability-based `routes`) are the easiest to read and give nothing
back: of these only Go and axum answer 405 by themselves, none prints a link,
and holes are text or checked only when a request arrives **[web]**.
Everything-in-the-type (Servant, Yesod's generated route type) gives links,
clients and Yesod's compile-time overlap check, at the price of macros or
type-level programming and the error messages their own authors call "a very
tedious message" **[web]**. The middle camp is a route as an ordinary value
with typed holes: OCaml's `routes` (candidate A almost exactly, including
`sprintf` for links), ZIO HTTP's `PathCodec` and `Endpoint`, Tapir,
routing-duplex, reitit. That camp gets links, listing, documentation and
clients from one definition, and it is the only one open to a language
without macros (D4169). Unison uses abilities for matching itself; the
result can't be listed and a wrong method is a 404 **[web]**, **[run:
`Routing.Abilities`]**.

**Recommendation: A, pipes**, with three things from the comparison built
in: paths are named values used both ways (`Paths.parcel` in the table and
`Paths.parcel.link id` wherever a link is printed); the query and the body
are declared on the path, so the listing and later the documentation and the
client see them; and a route list whose later route can never answer is
refused by the compiler (`theorem everyRouteReachable: Routes.unreachable
routes = [] := byComputing` checks today, and names the hidden route and the
one hiding it when it fails **[run]**). It is the shortest candidate that
keeps the program's own types in the holes, its messages are the plainest of
the four, and it is the design of the libraries whose users complain least.

**The case against it.** (1) `Path (ParcelId → Nat → h) h` is a type a
newcomer must be taught; Elm's users complain of exactly this type
("Avoid the complex types Url.Parser has … tricky type annotations" **[web]**),
and C's `"/parcels/{id:Nat}"` needs no teaching. (2) Holes are in order, not
by name: two `Nat` holes swapped compile, in A at every use. B fixes that and
costs more than twice the definitions today (22 lines against 9). (3) The proof that links read back is
general only for C's first-order form; for A it is per path, by test, until
`List` can hold `Type 1` values (§5, §8). (4) D is the only candidate where
forgetting to handle an address is a compile error.

None of this is hard to change later: all four build the same `Route`
value, so a second way of writing a route is an addition, not a migration.

**Questions for Matt** (§7 has the detail): Q1 pipes as the way routes are
written [rec: yes]; Q2 the query and body declared on the path, not read in
the handler [rec: yes]; Q3 routes tried in list order, with a list that hides
a route refused at compile time [rec: yes], against "most specific wins";
Q4 the checked-text form offered as a second way [rec: no, one way].

## 1. The comparison table

Each row is from the pages linked in §2 **[web]**. "Value" is what a program
can hold and ask questions of. "Link" is printing an address from the same
definition that reads it. A dash means the library has no such notion.

| Library | A route is | Holes | Query, body declared | Link | List, docs, client | Overlap of `/parcels/new` and `/parcels/{id}` | Path fits, method doesn't |
|---|---|---|---|---|---|---|---|
| Unison `routes` | an opaque computation in the `Route` ability; only the URI parser is a value | in order, typed (`Parser.nat`) | query in the parser or the handler; body in the handler, through the ability | no (parser is Elm's, one-way) | none | first alternative that doesn't skip | 404 (`skip`, then `notFound`) |
| Servant (`:<\|>`) | a type | named in the type, in order to the handler | all in the type | `safeLink` | client, docs, OpenAPI by other packages | none found | 405 |
| Servant (records) | a record of types | the same; routes are fields by name | all in the type | `fieldLink` | `genericClient` | none found | 405 |
| Yesod | a generated constructor of a route type | `#ParcelId`, in order | in the handler | `Route → Text` renderer | no client or OpenAPI in core | compile error unless marked `!` | 405 |
| Scotty | nothing (a registration) | `:id`, looked up by text | in the handler | no | none | first registered | 404 |
| web-routes-boomerang | one invertible parser-printer for a sum type | in order, into a constructor | paths only | yes | none | unverified | — |
| PureScript routing-duplex | one codec for a sum type | in order; query as record fields | query in the codec | yes (`print`) | none | — | — |
| Elm `elm/url` | a parser value, run only | in order, into a constructor | query in the parser | no (`Url.Builder` separately) | none | `oneOf` order | — |
| Elm `elm-app-url` | nothing: a `case` on segments | pattern variables, text | by hand | by a second hand-written function | none | arm order | — |
| Gleam wisp | nothing: a `case` on segments | pattern variables, text | in the handler | no | none | arm order | by hand (`require_method`) |
| Lean `Std.Http` | nothing: one `onRequest` | — | — | — | — | — | by hand |
| Tapir | a value (`Endpoint[A, I, E, O, R]`) | `path[Long]("id")`, in order into a tuple; `mapTo` a case class | all in the endpoint | through the client interpreter | server, sttp client, OpenAPI | list order; `EndpointVerifier` reports a shadowed endpoint | 405 when interpreted together |
| http4s DSL | nothing (a partial function) | extractors in a pattern (`LongVar(id)`) | query by a matcher object each; body in the handler | no | none | first `case` | 404 unless `->>` is used |
| ZIO HTTP `Routes` | a `RoutePattern` value | `int("id")`, in order into a tuple | in the handler | `pathCodec.format` | none | fixed beats hole, any order | 404, as far as the source read shows |
| ZIO HTTP `Endpoint` | a value | the same; `transformIn` to a case class | all in the endpoint | `endpoint.url` | client, OpenAPI | the same | the same |
| Giraffe | nothing (one handler); `Endpoint list` under endpoint routing | a format string, `"/parcels/%d"`, checked at compile time, in order | in the handler | no (`LinkGenerator` "doesn't work with routef") | names help OpenAPI under endpoint routing | first success in `choose` | falls through |
| Saturn | nothing (a builder) | as Giraffe | in the handler | no | none | regrouped by verb, then first | not-found handler |
| OCaml Dream | a route in a list, opaque | `:id`, looked up by text | in the handler | no | none | first, "even if a later route is more specific" | 404 (an open issue asks for 405) |
| OCaml `routes` | a typed path value, apart from the handler | in order, as arguments | paths only | `Routes.sprintf` | pattern text | fixed tried before hole | — |
| ppx_deriving_router | a constructor with a record, `[@GET "/parcels/:id"]` | record fields by name; the rest are query | query from the record | `href` | typed client | unverified | unverified |
| Clojure reitit | plain data: nested vectors and maps | `:id`, typed by a schema in the route's data | all in the route's data | `match-by-name` | names listed; OpenAPI modules | an error when the router is made, unless marked | 405 with the default handler |
| Rust axum | nothing (an opaque builder) | `"/{id}"`, typed by the handler's `Path<u64>` | in the handler, as extractors | no | none | fixed beats hole; true overlap panics | 405 with `Allow` |
| Go 1.22 `ServeMux` | nothing (text registered on a mux) | `{id}`, text by `PathValue` | in the handler | no | none | most specific wins; a tie panics at registration | 405 with `Allow` |

Counted from the table: a link from the same definition in 11 of 23 rows;
405 without the author's help in 7; any overlap check before a request
arrives in 5 (Yesod, Tapir's verifier, reitit, axum, Go); the query and body
visible to tools in 6 (Servant twice, Tapir, ZIO's `Endpoint`, reitit,
ppx_deriving_router for the query).

## 2. Each library

The same three routes in each: `GET /parcels/{id}` with a typed id, `GET
/parcels?status=…` with an optional parameter, `POST /parcels` with a JSON
body. Adapted from each library's documentation; not compiled.

### 2.1 Unison: routing through an ability

```unison
parcels : '{Route} ()
parcels =
  use Parser / &
  getOne = do
    id = route GET (s "parcels" / Parser.nat)
    ok.json (Json.object [("id", Json.nat id)])
  list = do
    status = route GET (s "parcels" & (do ParseQuery.text "status"))
    ok.text (Optional.getOrElse "all" status)
  create = do
    noCapture POST (s "parcels")
    p = decodeJson parcelDecoder
    ok.json (encode p)
  getOne <|> list <|> create
```

A handler is a computation in the `Route` ability. `route : Method → Parser
… → {Route} a` asks the ability whether the request is this route's and
returns the holes' values; if not, it skips and `<|>` tries the next. The
same ability reads headers and the body (`header`, `decodeJson`) and writes
the response (`ok.json`). Middleware is a function over such computations.
What it costs: the only value is the URI parser, which the README says is
"Based on the URL parser library for Elm" and so reads but doesn't print;
routes can't be listed, linked to, documented or checked for overlap; and
`tryRoute` skips on a wrong method, so `Route.run`, which ends in `notFound`,
answers 404 where 405 is due. Pages:
[routes](https://share.unison-lang.org/@unison/routes),
[uri-parser](https://share.unison-lang.org/@unison/uri-parser), and the
definitions `Route.route`, `Route.tryRoute`, `Route.run` of release 7.0.2.

The same thing runs in Stitchwort in under 60 lines
([Abilities.sw](routing/src/Routing/Abilities.sw)), over candidate A's paths,
with the same loss: `POST /parcels/7` is a 404 **[run]**. What Unison's
design gets right is everything after the match: reading the request and
answering through an ability keeps handlers free of a `request` parameter.
That belongs to the request pipeline (request-pipeline.md), and is
independent of how the match is written.

### 2.2 Servant

```haskell
data ParcelsAPI mode = ParcelsAPI
  { getOne :: mode :- "parcels" :> Capture "id" ParcelId :> Get '[JSON] Parcel
  , list   :: mode :- "parcels" :> QueryParam "status" Status :> Get '[JSON] [Parcel]
  , create :: mode :- "parcels" :> ReqBody '[JSON] NewParcel :> Post '[JSON] Parcel
  } deriving stock Generic
```

The API is a type; the server, a client (`genericClient`), links
(`safeLink`, `fieldLink`) and documentation are derived from it. Holes are
named in the type and reach the handler in order. 405 is right by design:
the source orders failures "404, 405 (bad method), 401, 415, 406, 400". The
complaints are about errors: the cookbook calls the `:<|>` form's "a very
tedious message", and Tweag's post introducing the record form says the
older style "quickly becomes unmanageable in real-world applications". The
record form's message names the field (`In the 'delete' field of a record`).
Pages: [API type](https://docs.servant.dev/en/latest/tutorial/ApiType.html),
[named routes](https://github.com/haskell-servant/servant/blob/master/doc/cookbook/named-routes/NamedRoutes.lhs),
[links](https://hackage-content.haskell.org/package/servant-0.20.3.0/docs/Servant-Links.html),
[Delayed.hs](https://github.com/haskell-servant/servant/blob/master/servant-server/src/Servant/Server/Internal/Delayed.hs),
[Tweag](https://www.tweag.io/blog/2022-02-24-named-routes/).

What to take: a route that carries its query and body is what makes the
client and the documentation possible. What not to: the mechanism.
microservices.md lists a type-level API under "avoid", and Stitchwort gets
typed holes without it (§4).

### 2.3 Yesod, Scotty, web-routes

```haskell
mkYesod "App" [parseRoutes|
/parcels            ParcelsR GET POST
/parcels/#ParcelId  ParcelR  GET
|]
getParcelR :: ParcelId -> Handler Value
```

Yesod's quasi-quoter generates a route type (`ParcelR ParcelId`), the
dispatch, and a renderer from route to text, and is the only library here
that refuses overlap at compile time: "By default, Yesod will ensure that no
two routes have the potential to overlap", with `!` to opt out. A resource
lists its methods, so 405 is automatic. Query and body are read in the
handler. The cost is Template Haskell (the project keeps a wiki page "Too
much Template Haskell?"). Scotty is `get "/parcels/:id" $ do pid <- pathParam
"id"`: names as text, a typo found by a request, no 405. web-routes-boomerang
has "a parser and a separate pretty-printer … both at once" for a sum type of
paths. Pages: [Yesod routing](https://www.yesodweb.com/book/routing-and-handlers),
[Scotty](https://hackage-content.haskell.org/package/scotty-0.22/docs/Web-Scotty.html),
[boomerang](https://hackage-content.haskell.org/package/web-routes-boomerang-0.28.4.6/docs/Web-Routes-Boomerang.html).

Yesod is candidate D with a generator. Its resource model (a path, then its
methods) is what makes 405 fall out.

### 2.4 PureScript routing-duplex, Elm

```purescript
route :: RouteDuplex' Route
route = root $ sum
  { "Parcel":  "parcels" / int segment
  , "Parcels": "parcels" ? { status: optional <<< string }
  }
-- parse route "/parcels/7" == Right (Parcel 7);  print route (Parcels { status: Just "lost" })
```

```elm
route : Parser (Route -> a) a
route =
  oneOf
    [ map Parcel  (s "parcels" </> int)
    , map Parcels (s "parcels" <?> Query.string "status")
    ]
```

routing-duplex is one codec that parses and prints, built with generics so
that "if you forget to handle a constructor, you'll get a compiler error";
path holes in order, query parameters as a record by name. Its issue tracker
is mostly about optional parameters (#40 "`optional` and `default` don't
distinguish missing vs. invalid values"), which is why §4's `Fit` keeps
"absent" and "there but unreadable" apart. Elm's parser is http.md §5.3's
`Path`; it reads only, and links are a second function. Its successor,
`elm-app-url`, goes back to a `case` on segments because users found the
types hard, and advises against factoring prefixes ("Don't try to be clever
here for the sake of … DRY"). Both are for the browser: no methods, no
bodies. Pages:
[routing-duplex](https://github.com/natefaubion/purescript-routing-duplex/blob/master/README.md),
[Url.Parser](https://github.com/elm/url/blob/master/src/Url/Parser.elm),
[elm-app-url](https://github.com/lydell/elm-app-url/blob/main/README.md).

### 2.5 Tapir, http4s, ZIO HTTP

```scala
val getParcel   = endpoint.get.in("parcels" / path[Long]("id")).errorOut(stringBody).out(jsonBody[Parcel])
val listParcels = endpoint.get.in("parcels").in(query[Option[String]]("status")).out(jsonBody[List[Parcel]])
val create      = endpoint.post.in("parcels").in(jsonBody[NewParcel]).out(jsonBody[Parcel])
```

```scala
val routes = HttpRoutes.of[IO] {
  case GET -> Root / "parcels" / LongVar(id)           => Ok(s"parcel $id")
  case GET -> Root / "parcels" :? StatusParam(maybeSt) => Ok(s"list $maybeSt")
  case req @ POST -> Root / "parcels"                  => req.as[NewParcel].flatMap(p => Created(p.address))
}
```

```scala
val getParcel = Endpoint(RoutePattern.GET / "parcels" / long("id")).out[Parcel]
val route     = getParcel.implement(id => ZIO.succeed(Parcel(id, "sent")))
```

Tapir is the fullest example of "an endpoint is a value, without its
logic": one endpoint becomes a server route, an sttp client request and an
OpenAPI document, and `EndpointVerifier` reports `GET /x/y/x, is shadowed
by: GET /x/*` from a list of them. Inputs accumulate into a tuple in order;
`mapTo` turns the tuple into a case class, so the same library offers holes
both ways. http4s is the pattern-match camp: nothing to inspect, 404 for a
wrong method unless the author writes `->>` (issue #234, "Core DSL returns
404 when 405 is called for"), and one matcher object per query parameter.
ZIO HTTP has both: a `RoutePattern` whose `PathCodec` decodes and formats,
and an `Endpoint` layer with `endpoint.url`, a client and OpenAPI; a fixed
segment "wins over a path parameter in the same position … whatever the
order of the routes". Pages: [Tapir](https://tapir.softwaremill.com/en/latest/endpoint/basics.html),
[verifier](https://tapir.softwaremill.com/en/latest/testing.html),
[errors](https://tapir.softwaremill.com/en/latest/server/errors.html),
[http4s dsl](https://http4s.org/v0.23/docs/dsl.html),
[#234](https://github.com/http4s/http4s/issues/234),
[route pattern](https://ziohttp.com/reference/routing/route_pattern),
[path codec](https://ziohttp.com/reference/routing/path_codec),
[endpoint](https://ziohttp.com/reference/endpoint).

### 2.6 Giraffe, Saturn

```fsharp
let webApp =
    choose [
        GET  >=> choose [
            routef "/parcels/%d" (fun (id: int64) -> text (string id))
            route  "/parcels" >=> listParcels ]
        POST >=> route "/parcels" >=> bindJson<NewParcel> (fun p -> Successful.OK p)
        RequestErrors.NOT_FOUND "Not Found" ]
```

`routef` is the nearest thing to candidate C: a format string (`%d` int64,
`%s` string, `%O` Guid) whose handler type the F# compiler checks, a feature
built into that compiler for `printf`. Holes come in order, several as a
tuple. Everything else is the handler's, 404 itself is a line the author
writes, and the open issue #569 is "LinkGenerator doesn't work with routef".
Saturn's `router { getf "/%d" getParcel; forward "/parcels" parcels }` adds
pipelines per group, and regroups routes by verb, so the order written isn't
the order tried. Pages:
[Giraffe docs](https://github.com/giraffe-fsharp/Giraffe/blob/master/DOCUMENTATION.md),
[#569](https://github.com/giraffe-fsharp/Giraffe/issues/569),
[Saturn routing](https://saturnframework.org/explanations/routing.html).

### 2.7 Dream, `routes`, ppx_deriving_router

```ocaml
Dream.router [
  Dream.scope "/parcels" [Dream.logger] [
    Dream.get "/:id" (fun req -> … Dream.param req "id" …);   (* text, looked up by name *)
    Dream.get ""     (fun req -> … Dream.query req "status" …);
  ] ]

let parcel () = Routes.(s "parcels" / int64 /? nil)           (* (int64 -> 'a, 'a) path *)
let link = Routes.sprintf (parcel ()) 42L                      (* "/parcels/42" *)

type t =
  | Parcel of { id : int } [@GET "/parcels/:id"]
  | Parcels of { status : string option } [@GET "/parcels"]
  [@@deriving router]
```

Three points on one line. Dream: a list of routes, with `scope` for a prefix
and its middleware, holes as text (a wrong name "raises an exception — the
program is buggy"), first match "even if a later route is more specific",
and an open issue (#504) asking for 405. `routes`: candidate A, almost token
for token; `(string -> int64 -> 'a, 'a) Routes.path` is our `Path (Text → Nat
→ h) h`, and the same value matches, prints its pattern and prints a link.
ppx_deriving_router: candidate D with the table generated from attributes,
named record fields for holes, the remaining fields as the query, `href` for
links and a typed client. Pages:
[Dream](https://camlworks.github.io/dream/),
[#504](https://github.com/camlworks/dream/issues/504),
[routes](https://github.com/anuragsoni/routes/blob/main/README.md),
[ppx_deriving_router](https://github.com/andreypopp/ppx_deriving_router).

### 2.8 reitit

```clojure
["/parcels" {:middleware [[wrap :auth]]}
 ["" {:name ::parcels
      :get  {:parameters {:query {(s/optional-key :status) s/Str}} :handler list-parcels}
      :post {:parameters {:body {:address s/Str}} :handler create-parcel}}]
 ["/:id" {:name ::parcel
          :get {:parameters {:path {:id s/Int}} :handler get-parcel}}]]
```

The purest "routes as data": nested vectors, with a map of data per route
that tools read (parameters, middleware, names). Nesting concatenates paths
and merges the data, so a group's middleware is one key on its parent. Links
are by name, `(r/match-by-name router ::parcel {:id 1})`. Its strictness on
overlap is the most interesting fact here: `/users/:id` beside
`/users/active` is "Router contains conflicting route paths" when the router
is made, unless marked `:conflicting true`. Nothing is checked before the
program runs, there being no types. Pages:
[name-based routing](https://github.com/metosin/reitit/blob/master/doc/basics/name_based_routing.md),
[conflicts](https://github.com/metosin/reitit/blob/master/doc/basics/route_conflicts.md),
[coercion](https://github.com/metosin/reitit/blob/master/doc/ring/coercion.md),
[default handler](https://github.com/metosin/reitit/blob/master/doc/ring/default_handler.md).

### 2.9 wisp, Lean, axum, Go

wisp says it outright: "Wisp doesn't have a special router abstraction,
instead we recommend using regular old pattern matching", with
`require_method` written in each arm for 405. Lean's `Std.Http` has a server
and no router: the whole interface is `onRequest`, and routing is whatever
is written inside it; the community routers on Reservoir copy axum
(unverified beyond their descriptions). axum: `"/{id}"` in the path and
`Path<u64>` in the handler, with nothing tying the two together, and the
message its own documentation apologises for: "Unfortunately Rust gives poor
error messages if you try to use a function that doesn't quite match what's
required by `Handler`" (`the trait bound fn(bool) -> impl Future {handler}:
Handler<_, _> is not satisfied`). Go: `"GET /parcels/{id}"`, "the most
specific pattern takes precedence", and a tie panics at registration with
both patterns named. Pages:
[wisp example](https://github.com/gleam-wisp/wisp/blob/main/examples/src/routing/app/router.gleam),
[Lean handler](https://github.com/leanprover/lean4/blob/master/src/Std/Http/Server/Handler.lean),
[axum handler errors](https://github.com/tokio-rs/axum/blob/main/axum/src/docs/debugging_handler_type_errors.md),
[axum routes](https://github.com/tokio-rs/axum/blob/main/axum/src/docs/routing/route.md),
[Go ServeMux](https://pkg.go.dev/net/http#ServeMux),
[Go routing](https://go.dev/blog/routing-enhancements).

## 3. The questions, settled by the comparison

**One value used both ways?** Yes. Every library that has it (`routes`, ZIO's
`PathCodec`, routing-duplex, boomerang, Tapir, Yesod, ppx_deriving_router)
treats it as a headline feature, and the ones that lack it have the open
issue (Giraffe #569) or the add-on (Gleam's Wayfinder, "typesafe method of
linking to paths", from its description only). In candidate A it cost one
more field in `Path` and no change to what a route looks like **[run]**: the
type that says "wants a handler of a `ParcelId`" also says "wants a
`ParcelId` to print", with `Text` in place of the handler's result. The
consequence for style: paths are named (`Paths.parcel`), as OCaml `routes`'
README does, since an address written inline in the table can't be linked
to.

**Holes in order or by name?** In order, for now. By name is better at the
use (`at.id`, `{ id = …, seq = … }`) and both Tapir and ZIO offer it as a
step after the tuple, but every library that has it derives the plumbing
(case classes, generics, a ppx). Written by hand in Stitchwort it is a record
type, a function that builds it with annotated parameters, and a getter per
hole: 22 lines of types and paths where A has 9 **[run]**. The annotations are
forced: `Path.for (id seq => { id, seq })` is "this is a function, but the
expected type is `_k`" **[run]**. Deriving from a type's description
(D4169, deriving-from-shape.md) could one day write `Path EventAt EventAt`
from the type and a pattern; that would be the time to add B over the same
`Route`.

**Query and body in the route?** Yes. The libraries split cleanly: where
they are declared (Servant, Tapir, ZIO `Endpoint`, reitit), documentation
and a client exist; where the handler reads them, they don't. Candidate A's
listing prints `GET /parcels ?status: Status` and `POST /parcels body:
Booking`; C's can't know the body **[run]**. One trap found by running it:
the body must not be read until the whole path has fitted. My first `Path.body`
refused `POST /parcels/7` with "the body is not a Booking" (400) where the
answer is 405, because `/parcels |> body` had matched a prefix **[run]**. The
query and the body come after the last segment, and a path with segments
left over is another route's.

**Operators, pipes, a list of segments, or checked text?**

- Operators (`s "parcels" </> int`) are what Elm, `routes`, http4s and ZIO
  use; Stitchwort has pipes and dot methods instead, which need nothing new
  and read the same.
- A list of segments, `[at "parcels", hole ParcelId.hole]`, with the
  handler's type computed from the list, doesn't work today: a segment
  holding a type lives in `Type 1`, and `List` takes `Type` only
  (`E-UNIVERSE` **[run]**). With a `List` over larger types it would, and it
  would bring the general proof with it (§5).
- Checked text works, which surprised me: `Pattern.Handler
  "/parcels/{id:Nat}"` is an ordinary function from a `Text` to a type, the
  compiler evaluates it on the literal, and an `[auto]` proof refuses a
  malformed pattern, all without macros **[run]**. Its limits are that a
  pattern can name only kinds the library knows (`Nat`, `Text`), so the
  program's own types are wrapped by hand in every handler, and that the
  messages are only as good as the library's type tricks: `{id:nat}` gives
  "expected `Nat`, but this has type `Request`" **[run]**.

**Abilities as Unison uses them?** Not for deciding which route. It is the
one design in the table whose routes can only be run (§2.1), which D4178
rules out. Abilities are right for what a handler may do (each group's row;
http.md §5.3 ran handlers with different rows in one list) and for reading
the request and stopping with an error, which is the pipeline paper's.

**Order and overlap; could the compiler say no route is unreachable?** Yes,
and it does **[run]**. `Routes.unreachable` compares shapes: a later route is
hidden when an earlier one of the same method takes every path it takes; a
hole "takes" a fixed segment exactly when its reader accepts that text. So
`/parcels/new` after `/parcels/{id: ParcelId}` is fine (a `ParcelId` doesn't
read "new"), and `/users/me` after `/users/{user: UserId}` is reported.
`theorem everyRouteReachable: Routes.unreachable routes = [] := byComputing`
checks for the nine routes, and for the bad list fails with

```
`Routes.unreachable Routing.Pipes.hidden = []` is false:
  left:  [("GET /users/me", "GET /users/{user: UserId}")]
```

The check is conservative in one direction: two holes of different kinds
are assumed not to cover each other, so it can miss a hidden route whose
hider is a differently named kind that accepts the same texts. The other
libraries choose between list order (Dream, http4s, Tapir, Unison), most
specific wins (Go, axum, ZIO, `routes`) and an error (Yesod, reitit). List
order plus a compile-time refusal gives Yesod's guarantee with Dream's
simplicity, and typed holes remove most of the cases that make "most
specific wins" attractive.

**Nesting?** Functions over lists: `Routes.under "admin" (Routes.behindSignIn
admin)`. A group whose handlers want more (a signed-in `UserId`) is a list of
`Route (UserId → Request → Response)`, and the wrapper that supplies it
turns it into the common type; putting such a route in the public list by
mistake is "expected `Route (Request → Response)`, but this has type `Route
(UserId → Request → Response)`" **[run]**. This is Dream's `scope` and
reitit's nested vectors, with the group's requirement in the type. The
listing shows it: `GET /admin/users/{user: UserId}/parcels signed in`.

## 4. The candidates, run

The project is [routing/](routing/): `src/Routing/Base.sw` (the request,
the handlers, `Route`, `Routes.find`, `describe`, `under`, `behindSignIn`,
`unreachable`), one file per candidate, and `mistakes/` (meant to be
refused; every message is in
[mistakes/messages.txt](routing/mistakes/messages.txt)). To run, from that
folder: `stitchwort test Routing.Pipes Routing.Records Routing.Patterns
Routing.Addresses Routing.Abilities`.

The routes: `POST /quotes` and `POST /parcels` (a body), `GET
/parcels?status=` (an optional query), `GET /parcels/new` beside `GET
/parcels/{id}` (an overlap), `GET /parcels/{id}/events/{seq}` (two holes),
`DELETE /parcels/{id}` (a second method on a path), and behind sign-in under
`/admin`: `GET /admin/users/{user}/parcels`, `POST
/admin/parcels/{id}/refund`. The requests and the answers every candidate
gives **[run]**:

| Request | Answer |
|---|---|
| `POST /parcels` with a booking | 201 |
| `POST /parcels` with a body that isn't one | 400 "the body is not a Booking" |
| `GET /parcels?status=booked` | 200 "list booked" |
| `GET /parcels?status=lost` | 400 "status is not a Status" |
| `GET /parcels/new` | 200 "a blank form" |
| `GET /parcels/7`, `GET /parcels/7/events/2` | 200 |
| `GET /parcels/seven` | 404 |
| `POST /parcels/7` | 405 "allow: GET,DELETE" |
| `GET /admin/users/grace/parcels`, unsigned then signed | 401, 200 |

What one `Route` is, shared by all four:

```
type Route (h: Type) = {
  method: Method,
  shape: List Segment,       -- Fixed "parcels", Typed "id" "ParcelId" takes
  extras: List Text,         -- "?status: Status", "body: Booking"
  run: Request → Fit h       -- Fits handler | Refused why (a 400) | NoFit
}
```

### 4.1 A. Pipes ([Pipes.sw](routing/src/Routing/Pipes.sw))

`Path f h` has four fields: the shape, the extras, `feed: f → Request → List
Text → Fit (h, List Text)` and `print: (Link → h) → f`. `at`, `hole`,
`query` and `body` are 15 to 20 lines each; the whole mechanism is 91 lines
with no new language feature. A path is polymorphic in `h`, which is what
lets one definition be used at `h = Request → Response` in the table and at
`h = Text` for a link.

Mistakes, and what the compiler says:

1. A handler that takes text where the hole gives a `ParcelId`: "expected
   `ParcelId → _h`, but this has type `Text → Request → Response`", pointing
   at the handler, with the note "`_h` is `Routing.Pipes.Route.on`'s implicit
   `h`, not worked out".
2. Two holes and a handler taking one: "expected `ParcelId → Nat → _h`, but
   this has type `ParcelId → Request → Response`".
3. A signed-in route in the public list: quoted in §3.
4. A link with a hole left out: "expected `Text`, but this has type `Nat →
   Text` … this expression is a function still waiting for one more
   argument".
5. A hidden route: quoted in §3.

All five point at the right place and name the program's own types. The one
wart is `_h`; an implicit the compiler could have filled from the list's type
(a finding, §8).

### 4.2 B. Records ([Records.sw](routing/src/Routing/Records.sw))

`Path r k`: `r` is the address's record type and `k` what the function that
builds it still wants; a finished path is `Path r r`. Each `hole` takes the
field a link reads its value from.

1. Wrong type: "expected `Text`, but this has type `ParcelId`", at `at.id`.
2. A hole the address hasn't got: "`ParcelAt` has no field or function
   `seq` … its fields are `id`". The best message in the paper.
3. The wrong field for a link: "expected `ParcelId`, but this has type
   `Nat`", if the types differ; silent if they don't.
4. A hole missing from a path: "expected `Path EventAt EventAt`, but this
   has type `Path EventAt (Nat → EventAt)`". Correct, and it takes knowing
   the mechanism to read.
5. A link with a hole left out: "this `EventAt` is missing `seq`".

Using it is pleasant and defining it is not: an address with no holes needs
`Path.for ({}: Nowhere)`, one hole needs a one-field record, and the body
doesn't fit the record (it isn't part of the address), so it got a second
form, `Route.taking`.

### 4.3 C. Checked text ([Patterns.sw](routing/src/Routing/Patterns.sw))

`Pattern.pieces` splits the text; `Takes: List Piece → Type → Type` computes
the handler's type from the pieces; `Route.on (pattern: Text) [auto fine:
Pattern.Fine pattern] (handler: Pattern.Handler pattern h)`. 101 lines, the
proof included.

1. A hole with no kind is text: "expected `Nat`, but this has type `Text`",
   at `ParcelId id`. Good.
2. A hole too few: "expected: `Nat → Routing.Patterns.Asks (Pattern.asks
   "/parcels/{id:Nat}/events/{seq:Nat}") (Request → Response)`, found:
   `Request → Response`". The machinery shows.
3. `{id:nat}`: "expected `Nat`, but this has type `Request`". Misleading: the
   unknown kind made the segment fixed text, so the handler's first argument
   is the request. The well-formedness proof would have caught it, but the
   type error is reported first. A library could do better (an unknown kind
   computing to a type named for the mistake); it shows that each message is
   the library author's work.
4. A brace left open: "`Pattern.Fine "/parcels/{id"` is false, so
   `Route.on` can't be called". Good.
5. A link with a hole left out: as A's.

It is the form everyone already knows, and for a service whose holes are
numbers and text it is the shortest. It loses the program's types in holes
and the query's and body's types in the listing, and a link repeats the
pattern text (a `def` would share it).

### 4.4 D. An address type ([Addresses.sw](routing/src/Routing/Addresses.sw))

A `Spot` reads an address and prints one; the table is a list of them; the
handlers are `Address.handlers: Address → List (Method, Request →
Response)`, a `match` with no catch-all.

1. A new address with no handlers: "missing case: no arm matches `Label _`",
   with the fix offered. The strongest guarantee of the four.
2. A table row that reads one address and prints another: caught only when
   the two addresses' records differ ("this `ParcelAt` is missing `id`");
   `Parcel` and `Refund` have the same record and would cross silently.
3. A row forgotten from the table: silent. The address can't be reached and
   its link prints as `/` **[guess: from the code, not run]**.

This is the design Yesod, routing-duplex and ppx_deriving_router generate,
and without the generator the table says everything twice. It also bends
D4178: the paths are a list of values, but what happens at each is a `match`,
so methods, query and body are invisible to a listing. With derivation it
would be the best for links; today it is the most to write.

## 5. The proof

Proved in [Patterns.sw](routing/src/Routing/Patterns.sw) **[run]**:

```
theorem Pieces.readPrint ∀ (pieces: List Piece) (args: Args pieces):
    Pieces.read pieces (Pieces.print pieces args) = Some args
```

For every path a text pattern can describe and every choice of values for
its holes, the address printed from the values reads back, by the route's
own reader, as those values. So a link made from a route's pattern is always
an address that route takes. It is ten lines with its lemma: induction on the pieces, std's
`Text.toNatToText` for a `Nat` hole, and `Text.beqOfEq` for a fixed segment.
`Route.on` and `Link.to` are written with exactly these two functions, so
the theorem is about the code that runs.

What it doesn't say: it is about the list of segments, not the address's
text. Joining segments with `/` and splitting again is the reader's job
(http.md §2), and a text hole holding a `/` round-trips only with
percent-encoding, which isn't in the samples.

For A and B the same fact holds for each path and is checked by test
("links are printed from the same values", "a printed link reads back"), not
proved in general: their `Path` is a pair of functions, with nothing to do
induction on. The general theorem needs the first-order form (a list of
segments, each carrying its hole) with A's surface on top, and that list
needs `List` over `Type 1` (§3). Each hole would bring its own law,
`hole.read (hole.show value) = Some value`, as `Kind.readShow` does here. I
would want that before calling A's links proved; it doesn't change what a
user writes.

## 6. Recommendation

**A, pipes**, as §0 says: named paths used both ways; query and body on the
path; list order with a compile-time refusal of a hidden route; `Routes.under`
and wrappers such as `Routes.behindSignIn` for groups. The listing is what
documentation and a client are later made from, with body types' shapes
coming from `@[json]`'s derivation (deriving-from-shape.md), so `|>
Booking.body` becomes `|> .body Booking` once that exists **[guess]**.

Why not the others. B is A with names, at more than twice the definitions until
derivation can write them. C can't put `ParcelId` in a hole, and a service
whose listing says `{id: Nat}` where it means a parcel has lost the thing
typed holes were for. D depends on a generator even more than B, and hides
methods from the list.

The case against A is in §0. The part I would weigh most is the first: the
`Path (ParcelId → h) h` type. It appears in every path's definition and in
messages 1 and 2. It could be softened without changing the design by an
alias, so that a user writes `def Paths.parcel: Path1 ParcelId` **[guess]**,
or by leaving paths' types to be inferred if top-level definitions may omit
them.

## 7. Questions for Matt

Numbered here Q1 to Q4; the orchestrator gives them D numbers.

**Q1. Routes are written with pipes (candidate A)?** The problem: four ways
to write the same list, differing in length, in what holes may hold and in
messages (§0's table). The change: the library offers `Path.root |> .at … |>
.hole …`, `Route.on method path handler`, and `path.link`. What it should
do: nine routes in 23 lines with the program's own types in holes, and links
that can't go stale **[run]**. **[rec: yes]**. The alternative with a real
claim is C if familiarity matters more than typed holes.

**Q2. The query and the body are declared on the path?** The problem: read
in the handler, they are invisible to a listing, documentation and a
client, and each handler chooses its own failure. The change: `|> .query
Status.hole` and `|> .body …` add arguments to the handler; absent, there
and unreadable, and a bad body are told apart by the library (400s). What it
should do: the listing shows `?status: Status` and `body: Booking`
**[run]**. A handler can still read `request.query` itself. **[rec: yes]**.

**Q3. Routes are tried in list order, and a list with a route that can never
answer doesn't compile?** The problem: `/users/me` written after
`/users/{user}` silently never answers in Dream, http4s and Unison; Go and
axum instead rank routes by specificity whatever the order. The change:
`Http.serve` (or `Routes.checked`) wants the proof that `Routes.unreachable
routes = []`, found by computing; the error names the hidden route and the
one hiding it. What it should do: Yesod's guarantee without a generator
**[run: as a theorem beside the list; as an `[auto]` argument is a guess]**.
**[rec: yes]**. The alternative, most specific wins, needs no ordering care
from the author but makes "which route answers" a rule to learn.

**Q4. Is the checked-text form offered as well?** The problem: `Route.on Get
"/parcels/{id:Nat}" …` is what people coming from Go, axum or Express
expect, and it works **[run]**; but it holds only `Nat` and `Text`, and two
ways to write a route is a cost in every example and review. **[rec: no,
one way]**; easy to add later, since it builds the same `Route`.

Not asked, because nothing built now depends on them: holes by name (B) and
the address type (D) wait for derivation; whether paths' types can be
shortened (§6).

## 8. Findings worth tickets

1. **`List` can't hold `Type 1` values.** `type Seg: Type 1 = | Typed (a:
   Type) (hole: Hole a)` is fine, `List Seg` is `E-UNIVERSE` **[run]**. A
   list of typed segments is the natural first-order form of a path, and the
   general link theorem for candidate A waits on it (§5).
2. **An ability named like the namespace's first part hides the namespace.**
   In `namespace Routing.Abilities`, declaring `ability Routing` made `import
   Routing.Base (…)` fail with "there's no namespace `Routing.Base`"
   **[run]**. The message should say the ability is in the way.
3. **`_h` in a mismatch that the context could settle.** `[Route.on Get
   Paths.parcel showByText]` in a `List (Route (Request → Response))` reports
   "expected `ParcelId → _h`" with "`_h` … not worked out", though the list's
   type fixes `h` **[run]**.
4. **A function into an unknown type can't be a bare lambda.** `Path.for (id
   seq => { id, seq })` against a parameter `(make: k)` is "this is a
   function, but the expected type is `_k`", even when the declared result
   type fixes `k` after the pipes are followed; every parameter and the
   record had to be annotated **[run]**. This is most of candidate B's
   cost.
5. **A type computed from text shows unreduced in messages.** "`Nat →
   Routing.Patterns.Asks (Pattern.asks "/parcels/…") (Request → Response)`"
   where the reduced form is `Nat → Nat → Request → Response` **[run]**. The
   expected type could be computed further before it is printed.
6. **`Route.on` defined beside an imported `Route`.** A namespace that adds
   `Route.on` to another namespace's `Route` can't have it called as
   `Route.on` from a third (`E-UNKNOWN-NAME`, or `E-AMBIGUOUS` if both are
   imported) **[run]**. It only matters for a library split the way these
   samples are.
7. **The body must be read after the whole path has fitted** (§3): a note
   for whoever builds `Path.body`, with the test that catches it (`POST
   /parcels/7` is 405, not 400).

## 9. What I couldn't verify

- Other languages' samples in §2 were adapted from documentation and not
  compiled.
- ZIO HTTP's answer to a wrong method (404) is from one source file; the
  routing tree wasn't read. Giraffe under endpoint routing, and
  ppx_deriving_router's 405 and overlap behaviour, weren't found.
- Servant's lack of an overlap check is "none found", not a statement in its
  docs.
- Complaints for Tapir, ZIO HTTP, reitit, Go and Unison weren't found in
  primary sources; the Elm and Yesod forum threads and Gleam's add-on
  routers were seen only as search summaries.
- Lean's community routers (LeanIO, Lithe) are known only from their
  registry descriptions.
- The messages in §4 are from tonight's compiler; `Route.on` is written with
  its namespace in the mistake files (finding 6), which doesn't change the
  messages' text.
