import Http.Fit (Fits)

--| That the two sides of an [`Http.Endpoint`] understand each other, whoever
--| wrote the handler: a call to a service that serves the endpoint gets
--| back what the handler gave ([`Http.Endpoint.callServed`]). So a pretend
--| server made of the endpoints that a program calls says what it was told
--| to say.
--|
--| Three things are asked. The types' JSON reads back
--| ([`Http.Endpoint.ReadsBack`], from [`Json.IsFaithful`] of each type). The
--| path reads back what it writes for these holes
--| ([`Http.Endpoint.Arrives`], from the holes' own laws). And no route
--| earlier in the list takes the request.
--| [`Http.Tests.Endpoint.stockServed`] is one endpoint's, whole.
--|
--| Not here: a handler that performs abilities, or that refuses or fails.
--| What a caller makes of any answer at all is
--| [`Http.Endpoint.callReads`]. And nothing is said of the network, or of a
--| service that was built from another definition.
-- A file of its own, so that programs using `Http` don't check these
-- proofs.

--| That a caller reads from the service's answer what the service wrote
--| into it, for every answer the endpoint's type has. Proved for an
--| endpoint as it was made: [`Http.Endpoint.onReadsBack`],
--| [`Http.Endpoint.noContentReadsBack`] and
--| [`Http.Endpoint.refusingReadsBack`].
def Http.Endpoint.ReadsBack (endpoint: Http.Endpoint a b): Prop :=
  ∀ (asked: Text) (answer: b) => endpoint.read asked (endpoint.write answer) = Ok answer

--| A body written from a value is read as that value, where its type's JSON
--| text reads back ([`Json.FaithfulAsText.textReadBack`]).
theorem Http.Client.readsResponded ∀ [a: Type] [auto codec: Json.Codec a] (status: Http.Status) (value: a) (asked: Text)
    (back: Json.decodeText (Json.encodeText value) = Ok value):
    Http.Client.reads asked (Http.respond status value) a = Ok value :=
  rewrite Bytes.utf8RoundTrip (Json.encodeText value), back

--| An endpoint made by [`Http.Endpoint.on`] reads back, where its type's
--| JSON text does.
theorem Http.Endpoint.onReadsBack ∀ [a b: Type] [auto codec: Json.Codec b] (method: Http.Method)
    (path: Http.Path a) (status: Http.Status)
    [auto shown: path.hides = []]
    [auto succeeds: status.code < 300]
    (back: ∀ (answer: b) => Json.decodeText (Json.encodeText answer) = Ok answer):
    Http.Endpoint.ReadsBack (Http.Endpoint.on method path b (status := status)) :=
  asked answer => rewrite succeeds then Http.Client.readsResponded status answer asked (back answer)

--| An endpoint with no body in its answer reads back.
theorem Http.Endpoint.noContentReadsBack ∀ [a: Type] (method: Http.Method) (path: Http.Path a)
    [auto shown: path.hides = []]:
    Http.Endpoint.ReadsBack (Http.Endpoint.noContent method path) :=
  asked answer => match answer with | () => byComputing

--| An endpoint with a type for a refusal reads back, where the endpoint
--| without it does and the refusal's JSON text does. `apart` says that the
--| endpoint without it never answers with the refusal's status:
--| `answer => byComputing` for one that was written out.
theorem Http.Endpoint.refusingReadsBack ∀ [a b r: Type] [auto codec: Json.Codec r]
    (endpoint: Http.Endpoint a b) (status: Http.Status)
    [auto clear: Http.Endpoint.unclear endpoint status = []]
    (before: Http.Endpoint.ReadsBack endpoint)
    (apart: ∀ (answer: b) => ((endpoint.write answer).status == status) = False)
    (back: ∀ (refusal: r) => Json.decodeText (Json.encodeText refusal) = Ok refusal):
    Http.Endpoint.ReadsBack (endpoint.refusing status r) :=
  asked answer =>
    match answer with
      | Ok answer => rewrite apart answer, before asked answer
      | Err refusal => rewrite DecEq.refl status, Http.Client.readsResponded status refusal asked (back refusal)

--| That the endpoint's request for these holes gets to a route on its path:
--| it has an address, it keeps the endpoint's method, and the path reads
--| the holes back from it. The first and the last come from the holes' laws,
--| such as [`Http.Hole.natIsSegment`] and [`Http.Hole.natReadShow`]; a text
--| hole of a segment needs [`Http.Link.isSegment`] of its text.
type Http.Endpoint.Arrives (a b: Type) (endpoint: Http.Endpoint a b) (holes: a): Prop = {
  addressed: endpoint.path.addresses (Http.Request.printed endpoint.method endpoint.path holes).path = True,
  method: (Http.Request.printed endpoint.method endpoint.path holes).method = endpoint.method,
  reads: endpoint.path.read
    (Http.Request.printed endpoint.method endpoint.path holes)
    (Http.Request.printed endpoint.method endpoint.path holes).path
    = Fits (holes, [])
}

--| A number written in digits isn't a text that no number is written as.
theorem Nat.toTextNot ∀ (n: Nat) (other: Text) (none: other.toNat = None): (n.toText == other) = False :=
  match same: n.toText == other with
    | False => byComputing
    | True =>
      let read := Eq.trans (Eq.cong Text.toNat (DecEq.sound same).flipped) (Text.toNatToText n)
      (Option.noneNotSome n (Eq.trans none.flipped read)).impossible

--| Every number can be a segment of an address.
theorem Http.Hole.natIsSegment ∀ (n: Nat): Http.Link.isSegment n.toText = True :=
  rewrite Nat.toTextNot n "" byComputing, Nat.toTextNot n "." byComputing, Nat.toTextNot n ".." byComputing

--| What a call comes to, whatever the other side answers: its answer as the
--| endpoint reads it, for holes that have an address.
theorem Http.Endpoint.callReads ∀ [a b: Type] (endpoint: Http.Endpoint a b) (to: Http.Origin)
    (holes: a) (respond: Http.Request → Http.Response)
    (addressed: endpoint.path.addresses (Http.Request.printed endpoint.method endpoint.path holes).path = True):
    let request := Http.Request.printed endpoint.method endpoint.path holes
    Http.Client.answeredBy respond (() => endpoint.call to holes)
      = endpoint.read ({ to, request }: Http.Call).line (respond request) :=
  rewrite addressed then
    match (respond (Http.Request.printed endpoint.method endpoint.path holes)).status.code < 300 with
      | True | False => byComputing

--| That the route doesn't answer the request: it takes another method, or
--| the address isn't its own.
def Http.Route.Passes (route: Http.Route e) (request: Http.Request): Prop :=
  (route.method.name == request.method.name ∧ (route.run request).onPath) = False

--| Of routes on the request's address, the first with its method is the one
--| that every route before it passes to.
theorem Http.Routes.findPassed ∀ [e: Effect.Effects]
    (before after: Http.Routes e)
    (route: Http.Route e) (request: Http.Request)
    (own: (route.method.name == request.method.name) = True)
    (fits: (route.run request).onPath = True)
    (passed: List.All (other => Http.Route.Passes other request) before):
    List.find
      ((before ++ [route, ..after]).filter (other => (other.run request).onPath))
      (.method.name == request.method.name)
      = Some route :=
  match before, passed with
    | [], passed => rewrite fits, own
    | [other, ..before], passed =>
      let rest := Http.Routes.findPassed before after route request own fits passed.right
      match on: (other.run request).onPath, takes: other.method.name == request.method.name with
        | True, True => (Bool.trueNotFalse passed.left).impossible
        | True, False => rewrite takes then rest
        | False, _ => rest

--| The route [`Http.Routes.taking`] picks is the first with the method,
--| where there is one.
theorem Http.Routes.takingFound ∀ [e: Effect.Effects]
    (onPath: List (Http.Route e)) (method: Http.Method)
    (route: Http.Route e)
    (found: List.find onPath (.method.name == method.name) = Some route):
    Http.Routes.taking onPath method = Some route :=
  rewrite found

--| [`Http.Endpoint.callServed`] asking only that *this* answer reads back.
--| For an answer that holds an `Instant` or a `Date`, whose JSON reads back
--| for the years 1 to 9999 alone, so that [`Http.Endpoint.ReadsBack`] can't be
--| proved: `back` is then from [`Http.Client.readsResponded`] and the type's
--| own theorem about such a value.
--|
--| Proof idea: the endpoint's route is the first that takes the request, so
--| the answer is what the endpoint writes, and [`Http.Endpoint.callReads`]
--| says that the call reads just that.
theorem Http.Endpoint.callServedOne ∀ [a b: Type] (endpoint: Http.Endpoint a b) (handler: a → b) (to: Http.Origin)
    (holes: a) (before after: Http.Routes _)
    [auto reachable: Http.Routes.hidden (before ++ [Http.Route.serving endpoint (given => handler given), ..after])
      = []]
    (arrives: Http.Endpoint.Arrives a b endpoint holes)
    (passed: List.All
      (other => Http.Route.Passes other (Http.Request.printed endpoint.method endpoint.path holes))
      before)
    (back: ∀ (asked: Text) => endpoint.read asked (endpoint.write (handler holes)) = Ok (handler holes)):
    Http.Client.answeredBy
      (Http.Routes.answer (before ++ [Http.Route.serving endpoint (given => handler given), ..after]))
      (() => endpoint.call to holes)
      = Ok (handler holes) :=
  let request := Http.Request.printed endpoint.method endpoint.path holes
  let route: Http.Route _ := Http.Route.serving endpoint (given => handler given)
  let runs: route.run request = Fits (() => endpoint.write (handler holes)) := rewrite arrives.reads
  let own: (route.method.name == request.method.name) = True :=
    rewrite arrives.method then DecEq.refl endpoint.method.name
  let taken :=
    Http.Routes.takingFound _ request.method route
      (Http.Routes.findPassed before after route request own (rewrite runs) passed)
  rewrite Http.Endpoint.callReads endpoint to holes _ arrives.addressed, taken, runs then back _

--| **A call gets back what the handler gave.** For a service whose routes
--| have the endpoint's among them, called at any origin: if the request
--| arrives ([`Http.Endpoint.Arrives`]), no route before the endpoint's takes
--| it ([`Http.Route.Passes`]; `()` where it is the first), and the types'
--| JSON reads back ([`Http.Endpoint.ReadsBack`]), the call is an `Ok` of the
--| handler's own answer, a refusal with a type of its own included.
--| Where only some answers read back, [`Http.Endpoint.callServedOne`].
theorem Http.Endpoint.callServed ∀ [a b: Type] (endpoint: Http.Endpoint a b) (handler: a → b) (to: Http.Origin)
    (holes: a) (before after: Http.Routes _)
    [auto reachable: Http.Routes.hidden (before ++ [Http.Route.serving endpoint (given => handler given), ..after])
      = []]
    (arrives: Http.Endpoint.Arrives a b endpoint holes)
    (passed: List.All
      (other => Http.Route.Passes other (Http.Request.printed endpoint.method endpoint.path holes))
      before)
    (back: Http.Endpoint.ReadsBack endpoint):
    Http.Client.answeredBy
      (Http.Routes.answer (before ++ [Http.Route.serving endpoint (given => handler given), ..after]))
      (() => endpoint.call to holes)
      = Ok (handler holes) :=
  Http.Endpoint.callServedOne endpoint handler to holes before after arrives passed (asked =>
    back asked (handler holes))

@[json]
type Http.Tests.Endpoint.Stock = { name: Text, note: Option Text }

@[json]
type Http.Tests.Endpoint.Sold = { why: Text }

def Http.Tests.Endpoint.stock: Http.Endpoint Nat (Result Http.Tests.Endpoint.Stock Http.Tests.Endpoint.Sold) :=
  Http.Endpoint.on Http.Method.Get (Http.Path.from "stock" |> .hole (Http.Hole.nat "id")) Http.Tests.Endpoint.Stock
    |> .refusing Http.Status.conflict Http.Tests.Endpoint.Sold

theorem Http.Tests.Endpoint.stockReadsBack: Http.Endpoint.ReadsBack Http.Tests.Endpoint.stock :=
  let stock: Json.IsFaithful Http.Tests.Endpoint.Stock := {
    whole = byComputing,
    fits = (scope => match | { name, note = None } | { name, note = Some _ } => byComputing),
    back = (match | { name, note = None } | { name, note = Some _ } => byComputing)
  }
  let sold: Json.IsFaithful Http.Tests.Endpoint.Sold :=
    { whole = byComputing, fits = (scope sold => byComputing), back = (sold => byComputing) }
  Http.Endpoint.refusingReadsBack _ _
    (Http.Endpoint.onReadsBack _ _ _ (stock' => (stock.asText byComputing).textReadBack stock' byComputing byComputing))
    (stock' => byComputing)
    (sold' => (sold.asText byComputing).textReadBack sold' byComputing byComputing)

--| For any handler and any number, the caller has what the handler gave, a
--| `Stock` or a `Sold`, from a service with another route before it.
theorem Http.Tests.Endpoint.stockServed ∀ (handler: Nat → Result Http.Tests.Endpoint.Stock Http.Tests.Endpoint.Sold)
    (id: Nat) (to: Http.Origin):
    Http.Client.answeredBy
      (Http.Routes.answer [
        Http.Route.fixed Http.Method.Post (Http.Path.from "stock") (() => Http.noContent),
        Http.Route.serving Http.Tests.Endpoint.stock (id => handler id)
      ])
      (() => Http.Tests.Endpoint.stock.call to id)
      = Ok (handler id) :=
  Http.Endpoint.callServed Http.Tests.Endpoint.stock handler to id
    [Http.Route.fixed Http.Method.Post (Http.Path.from "stock") (() => Http.noContent)]
    []
    {
      addressed = (rewrite Http.Hole.natIsSegment id),
      method = byComputing,
      reads = (rewrite Http.Hole.natReadShow "id" id)
    }
    (byComputing, ())
    Http.Tests.Endpoint.stockReadsBack
