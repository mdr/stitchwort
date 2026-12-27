import Http.Problem (Refused)

--| `Http.Endpoint`: one call of an API as a value, with all that both sides
--| of it have to agree on: the method, the path with its holes and body,
--| the type of the answer and its status. The service that answers it
--| makes its route from it, and a program that calls it makes the call.
--|
--|   import Std (Http, Result, SafeNat, Text)
--|   import Std.Http (Client, Endpoint, Hole, Origin, Path, Problem, Route)
--|   import Std.Http.Method (Get)
--|
--|   @[json]
--|   type Zone = { zone: SafeNat }
--|
--|   def Addresses.zone: Endpoint Text Zone := Endpoint.on Get (Path.from "zones" |> .hole (Hole.text "postcode")) Zone
--|
--|   -- The service that answers it.
--|   def Addresses.routes: Http.Routes e := [
--|     Route.serving Addresses.zone (postcode => if postcode.startsWith "IV" then { zone = 4 } else { zone = 1 })
--|   ]
--|
--|   -- A program that calls it.
--|   def addresses: Origin := Origin.of "http://addresses:8080"
--|
--|   def zoneOf (postcode: Text): {Client} Result Zone Problem := Addresses.zone.call addresses postcode
--|
--|   test "a zone" := (Client.answeredBy Addresses.routes.answer (() => zoneOf "IV27")).map (.zone.toNat) == Ok 4
--|
--| A handler that gives another type than the endpoint says doesn't
--| compile, and neither does a caller that reads a field the answer hasn't
--| got.
--|
--| **Either side does without the other.** An endpoint of somebody else's
--| API is only called; in a test it also gives the pretend server its
--| route. A service whose callers aren't written in Stitchwort only serves
--| it, and its OpenAPI document then says what is answered
--| ([`Http.OpenApi.document`]). And neither side needs one:
--| [`Http.Client.call`] takes a path and a type, and [`Http.Route.on`] a
--| path and a handler that gives any response.
--|
--| Two programs that share a definition agree as they were built. A
--| service built last week from an older one is still running with it.
-- (docs/proposals/http-client.md §4; docs/proposals/typed-http-client.md §3; D4229)

--| One call of an API: `a` is what the caller gives, the path's holes and
--| body as [`Http.Path`] has them, and `b` is what comes back. Made with
--| [`Http.Endpoint.on`], [`Http.Endpoint.fixed`] or
--| [`Http.Endpoint.noContent`], and [`Http.Endpoint.refusing`] for an API
--| whose refusal has a type of its own.
type Http.Endpoint (a: Type) (b: Type) = {
  method: Http.Method,
  path: Http.Path a,
  -- The statuses it is answered with, each with its body's shape.
  answers: List Http.Route.Answer,
  -- The answer as the service writes it.
  write: b → Http.Response,
  -- An answer as the caller reads it, given the call in one line ([`Http.Call.line`]) for the problem's words.
  read: Text → Http.Response → Result b Http.Problem
}

--| The endpoint for `method` at the path, answered with a `b` as JSON:
--| `Endpoint.on Get (Path.from "repos" |> .hole (Hole.text "name")) Repo`.
--| The service answers 200, or the status that is given,
--| `(status := Status.created)`; a caller takes any 2xx, as
--| [`Http.Client.call`] does.
--|
--| A path with a `.request` in it doesn't compile here: the handler would
--| see more of a request than the caller knows to send. For such a route,
--| [`Http.Route.on`].
def Http.Endpoint.on (method: Http.Method) (path: Http.Path a) (b: Type)
    [auto codec: Json.Codec b] (status: Http.Status := Http.Status.ok)
    [auto shown: path.hides = []]
    [auto succeeds: status.code < 300]:
    Http.Endpoint a b :=
  {
    method,
    path,
    answers = [{ status, shape = Some (Json.shapeOf b) }],
    write = answer => Http.respond status answer,
    read = asked response =>
      if response.status.code < 300 then Http.Client.reads asked response b else Err (Refused response asked)
  }

--| [`Http.Endpoint.on`] for a path with no holes:
--| `Endpoint.fixed Get (Path.from "health") Health`.
def Http.Endpoint.fixed (method: Http.Method) (path: Http.FixedPath) (b: Type)
    [auto codec: Json.Codec b] (status: Http.Status := Http.Status.ok)
    [auto succeeds: status.code < 300]:
    Http.Endpoint () b :=
  Http.Endpoint.on method path.path b (status := status)

--| The endpoint for `method` at the path, answered with no body:
--| `Endpoint.noContent Delete Paths.parcel`. The service answers 204; a
--| caller takes any 2xx, whatever is in it.
def Http.Endpoint.noContent (method: Http.Method) (path: Http.Path a)
    [auto shown: path.hides = []]:
    Http.Endpoint a () :=
  {
    method,
    path,
    answers = [{ status = Http.Status.noContent, shape = None }],
    write = _ => Http.noContent,
    read = asked response => if response.status.code < 300 then Ok () else Err (Refused response asked)
  }

--| Why `status` can't be the status of one more refusal of the endpoint, in
--| words, or `[]`: a caller couldn't tell the two answers apart.
def Http.Endpoint.unclear (endpoint: Http.Endpoint a b) (status: Http.Status): List Text :=
  (if status.code < 300 then ["${status} is a success, and a refusal's status is 300 or more"] else [])
    ++ (if endpoint.answers.any (.status == status) then ["${status} has a type already"] else [])

--| The endpoint, with a refusal that has a type of its own: answers with
--| this status hold an `r`.
--|
--|     -- … the program's own `Draft`, `Issue`, `Invalid` and `Paths`
--|     def Tracker.open: Endpoint (Text, Draft) (Result Issue Invalid) :=
--|       Endpoint.on Post Paths.issues Issue (status := Status.created) |> .refusing Status.unprocessable Invalid
--|
--| What comes back is then a [`Result`], on both sides: the service's
--| handler gives `Ok issue` or `Err invalid`, and a call gives it inside
--| the `Ok` that says there was an answer:
--|
--|     match Tracker.open.call tracker (name, draft) with
--|       | Ok (Ok issue) => …
--|       | Ok (Err invalid) => …
--|       | Err problem => …
--|
--| A refusal with any other status is a [`Http.Problem`], as it is for
--| every call: a 401, or the 500 of a service that failed. One with this
--| status whose body isn't an `r` is a `Misread`. A service made of
--| [`Http.Routes`] gives three statuses of its own accord, with an
--| [`Http.ApiError`] in them: 400 for a query or a body that doesn't read,
--| 404 for an address that no route has, and 405. So for a service of your
--| own choose another, such as 409 or 422, or a caller with the wrong
--| address may read the 404 as an `r`, if all of `r`'s fields are optional.
def Http.Endpoint.refusing (endpoint: Http.Endpoint a b) (status: Http.Status) (r: Type) [auto codec: Json.Codec r]
    [auto clear: Http.Endpoint.unclear endpoint status = []]:
    Http.Endpoint a (Result b r) :=
  {
    method = endpoint.method,
    path = endpoint.path,
    answers = endpoint.answers ++ [{ status, shape = Some (Json.shapeOf r) }],
    write = match
      | Ok answer => endpoint.write answer
      | Err refusal => Http.respond status refusal,
    read = asked response =>
      if response.status == status then (Http.Client.reads asked response r).map Err
      else (endpoint.read asked response).map Ok
  }

--| Calls the endpoint at this origin, given what its path's holes hold:
--| `Tracker.repo.call tracker name`. What comes back is an `Ok` of what
--| the endpoint says, or the [`Http.Problem`]. It is sent once. `within`,
--| `mostBody` and `headers` may follow, as in [`Http.Client.call`]; a header
--| is the caller's own to add, and no part of what the endpoint says.
def Http.Endpoint.call (endpoint: Http.Endpoint a b) (to: Http.Origin) (holes: a)
    (within: Duration := Duration.ofSeconds 5) (mostBody: Nat := Http.Call.usualBody) (headers: List (Text, Text) := [])
    [auto settable: Http.Client.headerFaults (headers.map (.fst)) = []]:
    {Http.Client} Result b Http.Problem :=
  let read := (response: Http.Response) =>
    endpoint.read ({ to, request = Http.Request.printed endpoint.method endpoint.path holes }: Http.Call).line response
  match Http.Client.callWhole endpoint.method to endpoint.path holes
    (within := within)
    (mostBody := mostBody)
    (headers := headers) with
    | Ok response => read response
    | Err (Refused response _) => read response
    | Err problem => Err problem

--| [`Http.Endpoint.call`] for a caller with nothing to decide: a problem
--| is a `Fail` with [`Http.Problem.describe`]'s words. A refusal the
--| endpoint has a type for ([`Http.Endpoint.refusing`]) is still given.
def Http.Endpoint.callOrFail (endpoint: Http.Endpoint a b) (to: Http.Origin) (holes: a)
    (within: Duration := Duration.ofSeconds 5) (mostBody: Nat := Http.Call.usualBody) (headers: List (Text, Text) := [])
    [auto settable: Http.Client.headerFaults (headers.map (.fst)) = []]:
    {Http.Client, Fail} b :=
  match endpoint.call to holes (within := within) (mostBody := mostBody) (headers := headers) with
    | Ok answer => answer
    | Err problem => problem.fail

--| The route that answers the endpoint: `Route.serving Tracker.repo (name => …)`.
--| The handler takes what the path's holes hold and gives what the
--| endpoint says, which is written with the endpoint's status. It may
--| refuse and fail as every handler may ([`Http.Route.on`]), and the route
--| stands in one list with any others.
--|
--| A description of the service has its answers' statuses and schemas
--| ([`Http.OpenApi.document`]). A handler whose answer needs a header of its
--| own is an [`Http.Route.on`], on the endpoint's `method` and `path`. In a
--| rule about every request its proof is an [`Http.Route.handles`], as a
--| `Route.on`'s is.
def Http.Route.serving (endpoint: Http.Endpoint a b) (handler: a → {Throw Http.ApiError, Fail | e} b): Http.Route e :=
  Http.Route.described endpoint.method endpoint.path (given => endpoint.write (handler given)) endpoint.answers

-- Tests

def Http.Tests.Endpoint.api: Http.Origin := Http.Origin.of "https://api.example.com/v2"

def Http.Tests.Endpoint.item: Http.Path Text := Http.Path.from "items" |> .hole (Http.Hole.text "name")

--| Renaming an item: a text on 200, a list of texts on 422.
def Http.Tests.Endpoint.rename: Http.Endpoint (Text, Text) (Result Text (List Text)) :=
  Http.Endpoint.on Http.Method.Put (Http.Tests.Endpoint.item |> .body Text) Text
    |> .refusing Http.Status.unprocessable (List Text)

def Http.Tests.Endpoint.add: Http.Endpoint () Text :=
  Http.Endpoint.fixed Http.Method.Post (Http.Path.from "items") Text (status := Http.Status.created)

def Http.Tests.Endpoint.drop: Http.Endpoint Text () :=
  Http.Endpoint.noContent Http.Method.Delete Http.Tests.Endpoint.item

def Http.Tests.Endpoint.routes: Http.Routes e := [
  Http.Route.serving Http.Tests.Endpoint.rename ((name, to) =>
    if name == "gone" then Http.refuse Http.Status.notFound "no_such_item" "no"
    else if to == "" then Err ["empty"]
    else Ok "${name} is ${to}"),
  Http.Route.serving Http.Tests.Endpoint.add (() => "new"),
  Http.Route.serving Http.Tests.Endpoint.drop (name => if name == "stuck" then Fail.fail "stuck" else ())
]

test "Http.Endpoint.call: the answer, the refusal with a type, and any other refusal a Problem" :=
  let renamed := (name to: Text) =>
    match Http.Client.answeredBy Http.Tests.Endpoint.routes.answer (() =>
      Http.Tests.Endpoint.rename.call Http.Tests.Endpoint.api (name, to)) with
      | Ok (Ok text) => text
      | Ok (Err faults) => "refused: ${faults}"
      | Err problem => problem.describe
  [renamed "a" "b", renamed "a" "", renamed "gone" "b", renamed ".." "b"]
    == ["a is b", "refused: [\"empty\"]", "PUT https://api.example.com/v2/items/gone: refused, 404",
      "PUT https://api.example.com/v2/items/..: can't be sent: a hole of its path is empty, `.` or `..`"]

test "Http.Endpoint.call: a refusal of that status with another body is a Misread, and any 2xx is the answer" :=
  let answered := (response: Http.Response) =>
    "${Http.Client.answeredBy (_ => response) (() => Http.Tests.Endpoint.rename.call Http.Tests.Endpoint.api ("a", "b"))}"
  [
    answered (Http.respond Http.Status.unprocessable "no"),
    answered (Http.created "b"),
    answered Http.noContent,
    answered (Http.respond (Http.Status.of 301) "elsewhere")
  ]
    == ["Err (PUT https://api.example.com/v2/items/a: 422, and the answer doesn't read: expected a list, found \"***\")",
      "Ok (Ok \"b\")",
      "Err (PUT https://api.example.com/v2/items/a: 204, and the answer doesn't read: line 1, column 1: expected a value, found the end)",
      "Err (PUT https://api.example.com/v2/items/a: refused, 301)"]

--| What each call made was given: its limits and its `x-a`.
def Http.Tests.Endpoint.given (prog: () → {Http.Client} a): List Text :=
  Emit.toList (() =>
    handle prog() with
      | return _ => ()
      | Http.Client.send call, resume =>
        Emit.emit "${call.within.toMillis} ${call.mostBody} ${call.request.headers.get "x-a"}"
        resume (Ok Http.noContent))
    |> .fst

test "Http.Endpoint.call: a call's own limits and headers" :=
  let drop := Http.Tests.Endpoint.drop
  let api := Http.Tests.Endpoint.api
  let plain := Http.Tests.Endpoint.given (() => drop.call api "a")
  let own := Http.Tests.Endpoint.given (() =>
    Fail.toResult (() =>
      drop.callOrFail api "a" (within := Duration.ofSeconds 1) (mostBody := 9) (headers := [("x-a", "1")])))
  plain ++ own == ["5000 1048576 None", "1000 9 Some \"1\""]

test "Http.Endpoint.callOrFail: the answer, or a Fail with the problem's words" :=
  let dropped := (name: Text) =>
    Fail.toResult (() =>
      Http.Client.answeredBy Http.Tests.Endpoint.routes.answer (() =>
        Http.Tests.Endpoint.drop.callOrFail Http.Tests.Endpoint.api name))
  [dropped "a", dropped "stuck"] == [Ok (), Err "DELETE https://api.example.com/v2/items/stuck: refused, 500"]

test "Http.Route.serving: answers with the endpoint's status" :=
  [
    Http.Request.to Http.Method.Post Http.Tests.Endpoint.add.path (),
    Http.Request.to Http.Method.Delete Http.Tests.Endpoint.item "a",
    Http.Request.to Http.Method.Put Http.Tests.Endpoint.rename.path ("a", "b"),
    Http.Request.to Http.Method.Put Http.Tests.Endpoint.rename.path ("a", "")
  ].map
    (.map (request => (Http.Tests.Endpoint.routes.answer request).status))
    == [Some Http.Status.created, Some Http.Status.noContent, Some Http.Status.ok, Some Http.Status.unprocessable]

type Http.Tests.Endpoint.Held = { held: Http.Request }

test "Http.Path.hides: a .request anywhere in it, a record's field too, and nothing else" :=
  let asked: Http.Path (Text, Http.Request) := Http.Tests.Endpoint.item |> .request
  let inRecord := Http.Path.of (held => { held }) |> .with .held (Http.Path.from "x" |> .request) |> .path
  asked.hides.length == 1
    ∧ (inRecord: Http.Path Http.Tests.Endpoint.Held).hides.length == 1
    ∧ Http.Tests.Endpoint.rename.path.hides == []

test "Http.Endpoint.unclear: a success, and a status that has a type" :=
  [Http.Status.created, Http.Status.unprocessable, Http.Status.conflict].map (status =>
    (Http.Endpoint.unclear Http.Tests.Endpoint.rename status).length)
    == [1, 1, 0]

test "Http.OpenApi.document: an endpoint's route has its answers' statuses and schemas" :=
  let document := Http.OpenApi.document "Items" "1" Http.Tests.Endpoint.routes
  let responses := (address method: Text) =>
    (document.field "paths").flatMap (.field address)
      |> .flatMap (.field method)
      |> .flatMap (.field "responses")
      |> match
        | Some (JObject entries) => entries.map (.fst)
        | _ => []
  [responses "/items/{name}" "put", responses "/items/{name}" "delete", responses "/items" "post"]
    == [["200", "400", "422", "500"], ["204", "500"], ["201", "500"]]

test "Http.Endpoint: a form is sent by the call and read by the route" :=
  let refund := Http.Endpoint.on Http.Method.Post (Http.Path.from "refunds" |> .form) Text
  let routes: Http.Routes _ := [Http.Route.serving refund (fields => (fields.map (.fst)).joinWith ",")]
  let api := Http.Origin.of "http://a.example"
  (Http.Client.answeredBy routes.answer (() => refund.call api [("a", "1 & 2"), ("b[c]", "é"), ("a", "")])).toOption
    == Some "a,b[c],a"
