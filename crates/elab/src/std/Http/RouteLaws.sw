import Http.Method (Head)
import Http.Fit (Fits, Refused, NoFit)

--| Facts about a whole service, proved from its list of routes.
--|
--| A theorem about one handler says nothing of the service: another route
--| may answer, or none. [`Http.Routes.everyAnswer`] is the step from the
--| routes to the service: what holds of the library's own 404 and 405 and
--| of every route holds of the answer to any request.
--|
--| [`Http.Routes.everyAnswerExample`] and
--| [`Http.Routes.everyAnswerHandlerExample`] below are two such theorems.
--|
--| The last argument has one proof for each route, in the list's order,
--| then `()`: [`Http.Route.onKeeps`] for a `Route.on`,
--| [`Http.Route.fixedKeeps`] for a `Route.fixed`, and
--| [`Http.Route.skips`] for a route whose method can't be the request's.
--| The goal of each is about that route's handler alone, run as the
--| service runs it.
--|
--| **A service whose handlers perform abilities of its own** (a count in
--| `State`) is a function from the request, and its fact is stated round
--| the handlers that run it. The law for it is
--| [`Http.Routes.everyRespond`]. Its property says what the service does
--| with the routes' answer: a `let` of a thunk with the service's own type,
--| holding the service's body with `answer ()` where the routes were, and
--| then the fact about that thunk
--| ([`Http.Tests.countingGetChangesNothing`] has one). The type on the
--| `let` is needed: the service's row and the routes' are the same
--| abilities kept in different orders, and the thunk is where the one
--| becomes the other, as it does inside the service.
--|
--| With it, `_` for the routes finds the list inside the service. That
--| holds where the handlers perform one ability besides `Throw` and
--| `Fail`. With two or more, write the routes as a named list over the
--| operations its handlers use and give the law that list
--| ([`Http.Tests.tallyRoutes`], [`Http.Tests.tallyingGetChangesNothing`]).
-- A file of its own, so that programs using `Http` don't check these
-- proofs.

--| Whether the route may answer a request sent with `method`: its own
--| method, and for a `Get` route `HEAD` as well ([`Http.Routes.find`]).
def Http.Route.takes (route: Http.Route e) (method: Http.Method): Bool :=
  route.method.name == method.name ∨ (method.name == "HEAD" ∧ route.method.name == "GET")

--| What [`Http.Routes.taking`] picks is one of the routes, and takes the
--| method.
theorem Http.Routes.takingSome ∀ (onPath: List (Http.Route e)) (method: Http.Method) (route: Http.Route e)
    (taken: Http.Routes.taking onPath method = Some route):
    route.takes method = True ∧ route ∈ onPath :=
  match first: List.find onPath (.method.name == method.name), method, taken with
    | Some found, _, taken =>
      match List.findSome onPath _ found first with
        | Both same member => rewrite <- Option.someInjective taken then Both (rewrite same) member
    | None, Head, taken =>
      match List.findSome onPath _ route taken with
        | Both get member => Both (rewrite get then Bool.orTrue _) member
    | None, _, taken => cases

--| What a property of answers asks of one route, for
--| [`Http.Routes.everyAnswer`] and [`Http.Routes.everyRespond`]: where the
--| route takes the request's method ([`Http.Route.takes`]), `holds` of its
--| handler wherever the request fits it, and of the refusal wherever the
--| address is the route's and its query or body doesn't read. A request
--| the route doesn't fit asks nothing. Proved for a route as it was written
--| by [`Http.Route.onKeeps`] and [`Http.Route.fixedKeeps`], and for a route
--| whose method isn't the request's by [`Http.Route.skips`].
type Http.Route.Keeps (e: Effect.Effects) (route: Http.Route e)
    (request: Http.Request) (holds: (() → {Throw Http.ApiError, Fail | e} Http.Response) → Prop): Prop =
  | Kept
      (answers: ∀ (takes: route.takes request.method = True) (run: ()
    → {Throw Http.ApiError, Fail | e} Http.Response) (fits: route.run request = Fits run) => holds (() => run ()))
      (refuses: ∀ (takes: route.takes request.method = True) (error: Http.ApiError) (refused: route.run request
    = Refused error) => holds (() => Throw.throw error))

--| What the path found, if the request fitted.
def Http.Fit.found: (fit: Http.Fit a) → Option a := match some | Fits found => found

--| The refusal, if the address was the path's own and the request wrong.
def Http.Fit.refusal: (fit: Http.Fit a) → Option Http.ApiError := match some | Refused error => error

--| A route made by [`Http.Route.on`] keeps a property that holds of its
--| handler, whatever the path's holes held, and of every refusal its path
--| gives for this request (a query or a body that doesn't read: a path of
--| fixed segments and segment holes gives none). `answers` is about
--| `handler value` as the service runs it, so a handler that throws or
--| fails is covered by what `holds` says of a thunk that does.
theorem Http.Route.onKeeps ∀ [e: Effect.Effects] (method: Http.Method) (path: Http.Path a)
    (handler: a → {Throw Http.ApiError, Fail | e} Http.Response) (request: Http.Request)
    (holds: (() → {Throw Http.ApiError, Fail | e} Http.Response) → Prop)
    (answers: ∀ (value: a) => holds (() => handler value))
    (refuses: ∀ (error: Http.ApiError) (refused: path.read request request.path = Refused error) => holds (() =>
      Throw.throw error)):
    Http.Route.Keeps e (Http.Route.on method path handler) request holds :=
  Http.Route.Keeps.Kept
    (takes run fits =>
      match path.read request request.path, fits with
        | Fits (value, []), fits => rewrite <- Option.someInjective (Eq.cong Http.Fit.found fits) then answers value
        | Fits (_, [_, .._]), fits => cases
        | Refused _, fits => cases
        | NoFit, fits => cases)
    (takes error refused =>
      match path.read request request.path, refused with
        | Refused found, refused =>
          rewrite <- Option.someInjective (Eq.cong Http.Fit.refusal refused) then refuses found byComputing
        | Fits (_, []), refused => cases
        | Fits (_, [_, .._]), refused => cases
        | NoFit, refused => cases)

--| A route made by [`Http.Route.fixed`] keeps a property that holds of
--| its handler: a path with no holes refuses nothing.
theorem Http.Route.fixedKeeps ∀ [e: Effect.Effects] (method: Http.Method) (path: Http.FixedPath)
    (handler: () → {Throw Http.ApiError, Fail | e} Http.Response) (request: Http.Request)
    (holds: (() → {Throw Http.ApiError, Fail | e} Http.Response) → Prop) (answers: holds (() => handler ())):
    Http.Route.Keeps e (Http.Route.fixed method path handler) request holds :=
  Http.Route.Keeps.Kept
    (takes run fits =>
      match Http.Path.strip path.segments request.path, fits with
        | Some [], fits => rewrite <- Option.someInjective (Eq.cong Http.Fit.found fits) then answers
        | Some [_, .._], fits => cases
        | None, fits => cases)
    (takes error refused =>
      match Http.Path.strip path.segments request.path, refused with
        | Some [], refused => cases
        | Some [_, .._], refused => cases
        | None, refused => cases)

--| A route that doesn't take the request's method keeps every property:
--| it never answers the request. With `looking: request.method = Get` in
--| scope, a `Post` route is `Http.Route.skips _ _ _ (rewrite looking)`.
theorem Http.Route.skips ∀ (route: Http.Route e)
    (request: Http.Request) (holds: (() → {Throw Http.ApiError, Fail | e} Http.Response) → Prop)
    (other: route.takes request.method = False):
    Http.Route.Keeps e route request holds :=
  Http.Route.Keeps.Kept
    (takes run fits => (Bool.trueNotFalse (Eq.trans takes.flipped other)).impossible)
    (takes error refused => (Bool.trueNotFalse (Eq.trans takes.flipped other)).impossible)

--| Induction over a service's routes, for what [`Http.Routes.respond`]
--| does with a request: a property of computations holds of it when it
--| holds of the library's 404 ([`Http.Routes.notFound`]), of its 405 for
--| any list of methods ([`Http.Routes.notAllowed`]), and every route keeps
--| it ([`Http.Route.Keeps`]). `holds` is about a thunk with the routes'
--| own abilities, so it can say what a handler round it would see: the
--| state after, the response [`Http.answer`] makes of it.
--|
--| A `HEAD` answered by a `Get` route is covered by `Keeps`, which asks
--| about every route that takes the method. Proof idea: `find` picks a
--| route of the list that takes the method ([`Http.Routes.takingSome`]),
--| and what it does with it is one of `Keeps`'s two cases; otherwise it
--| gives the 404 or the 405.
theorem Http.Routes.everyRespond ∀ (routes: Http.Routes e) (request: Http.Request)
    (holds: (() → {Throw Http.ApiError, Fail | e} Http.Response) → Prop)
    (notFound: holds (() => Throw.throw Http.Routes.notFound))
    (notAllowed: ∀ (allowed: List Http.Method) => holds (() => Throw.throw (Http.Routes.notAllowed allowed)))
    (each: List.All (route => Http.Route.Keeps e route request holds) routes):
    holds (() => Http.Routes.respondUnchecked routes request) :=
  match taken: Http.Routes.taking (routes.filter (route => (route.run request).onPath)) request.method with
    | Some route =>
      match Http.Routes.takingSome _ request.method route taken with
        | Both takes onPath =>
          match List.allMem _ route routes each (List.memFilter routes _ onPath).left with
            | Http.Route.Keeps.Kept answers refuses =>
              match ran: route.run request with
                | Fits run => answers takes run ran
                | Refused error => refuses takes error ran
                | NoFit => notFound
    | None =>
      match (routes.filter (route => (route.run request).onPath)).isEmpty with
        | True => notFound
        | False => notAllowed _

--| A fact about every answer of a service, from its routes: whatever is
--| asked, `holds` of the answer (`routes.answer request`,
--| [`Http.Routes.answer`]) when it holds of the answer the library's 404
--| makes, of its 405's for any methods, and of each route's
--| ([`Http.Route.Keeps`]; one proof for each route in the list's order,
--| then `()`). The answer is a thunk because the routes may perform
--| abilities; for routes that perform none, `holds` is
--| `answer => … (answer ()) …`.
--|
--| Each route's goal is about its handler run as the service runs it,
--| `Http.answer (_ => handler value) request`: so a handler's refusal is
--| its response, and a failure the 500. A `HEAD` is asked of the `Get`
--| routes too.
theorem Http.Routes.everyAnswer ∀ [e: Effect.Effects]
    (routes: Http.Routes e)
    [auto reachable: Http.Routes.hidden routes = []]
    (request: Http.Request) (holds: (() → {e} Http.Response) → Prop)
    (notFound: holds (_ => Http.answer (_ => Throw.throw Http.Routes.notFound) request))
    (notAllowed: ∀ (allowed: List Http.Method) => holds (_ =>
      Http.answer (_ => Throw.throw (Http.Routes.notAllowed allowed)) request))
    (each: List.All
      (route => Http.Route.Keeps e route request (answer => holds (_ => Http.answer (_ => answer ()) request)))
      routes):
    holds (_ => Http.Routes.answer routes request) :=
  Http.Routes.everyRespond routes request
    (answer => holds (_ => Http.answer (_ => answer ()) request))
    notFound
    notAllowed
    each

--| A `DELETE` is never answered 200 by routes that take only `GET`,
--| `HEAD` and `POST`: every route is skipped, so the answer is the
--| library's 404 or 405.
theorem Http.Routes.everyAnswerExample ∀ (request: Http.Request)
    (deleting: request.method = Http.Method.Delete):
    (Http.Tests.heads.answer request).status.code ≠ 200 :=
  Http.Routes.everyAnswer Http.Tests.heads request (answer => (answer ()).status.code ≠ 200) cases (allowed => cases) (
    Http.Route.skips _ _ _ (rewrite deleting),
    Http.Route.skips _ _ _ (rewrite deleting),
    Http.Route.skips _ _ _ (rewrite deleting),
    Http.Route.skips _ _ _ (rewrite deleting),
    ()
  )

--| Whatever is asked of a route with a query parameter, the answer says
--| it is JSON: the handler's, the 400 for a parameter that doesn't read,
--| and the library's 404 and 405.
theorem Http.Routes.everyAnswerHandlerExample ∀ (request: Http.Request):
    (Http.Tests.toolRoutes.answer request).headers.get "content-type" = Some "application/json" :=
  Http.Routes.everyAnswer Http.Tests.toolRoutes request
    (answer => (answer ()).headers.get "content-type" = Some "application/json")
    byComputing
    (allowed => byComputing)
    (Http.Route.onKeeps _ _ _ _ _ (wanted => byComputing) (error refused => byComputing), ())

--| A service that counts in `State`, its routes inside it, behind a guard
--| that refuses a `DELETE`: what [`Http.Tests.countingGetChangesNothing`]
--| is about.
def Http.Tests.counting (request: Http.Request): {Throw Http.ApiError, Fail, State Nat} Http.Response :=
  if request.method.name == "DELETE" then Http.refuse Http.Status.methodNotAllowed "no_delete" "nothing is deleted"
  else ()
  Http.Routes.respond
    [
      Http.Route.fixed Http.Method.Get (Http.Path.from "count") (() => Http.ok "${(State.get (): Nat)}"),
      Http.Route.on Http.Method.Post (Http.Path.from "count" |> .hole (Http.Hole.nat "by")) (by =>
        State.put ((State.get (): Nat) + by)
        Http.ok "counted")
    ]
    request

--| A `GET` leaves the count as it was, whatever its address: a fact about
--| every route of a service that keeps state, the routes found inside
--| `Http.Tests.counting` (`_`). The property is the service's body with
--| `answer ()` where its routes were.
theorem Http.Tests.countingGetChangesNothing ∀ (request: Http.Request) (count: Nat)
    (looking: request.method = Http.Method.Get):
    (State.run count (() => Http.answer Http.Tests.counting request)).fst = count :=
  Http.Routes.everyRespond _ request
    (answer =>
      let service: () → {Throw Http.ApiError, Fail, State Nat} Http.Response := () =>
        if request.method.name == "DELETE" then
          Http.refuse Http.Status.methodNotAllowed "no_delete" "nothing is deleted"
        else ()
        answer ()
      (State.run count (() => Http.answer (_ => service ()) request)).fst = count)
    (rewrite looking)
    (allowed => rewrite looking)
    (Http.Route.fixedKeeps _ _ _ _ _ (rewrite looking), Http.Route.skips _ _ _ (rewrite looking), ())

--| Routes over the operations their handlers use: `count ()` reads a
--| number and `keep` replaces it, wherever it is kept.
def Http.Tests.tallyRoutes (count: () → {e} Nat) (keep: Nat → {e} ()): Http.Routes e := [
  Http.Route.fixed Http.Method.Get (Http.Path.from "count") (() => Http.ok "${count ()}"),
  Http.Route.fixed Http.Method.Post (Http.Path.from "count") (() =>
    keep (count () + 1)
    Http.ok "counted")
]

--| [`Http.Tests.tallyRoutes`] with the number in `State` and a note of
--| every change in `Emit`: two abilities of the service's own.
def Http.Tests.tallying (request: Http.Request): {Throw Http.ApiError, Fail, State Nat, Emit Text} Http.Response :=
  (Http.Tests.tallyRoutes (() => State.get ()) (next =>
        Emit.emit "now ${next}"
        State.put next)).respond request

--| A `GET` leaves the tally as it was: the same fact for a service with
--| two abilities of its own, by its named routes.
theorem Http.Tests.tallyingGetChangesNothing ∀ (request: Http.Request) (count: Nat)
    (looking: request.method = Http.Method.Get):
    (Emit.toListIn (() => State.run count (() => Http.answer Http.Tests.tallying request))).snd.fst = count :=
  Http.Routes.everyRespond
    (Http.Tests.tallyRoutes (() => State.get ()) (next =>
      Emit.emit "now ${next}"
      State.put next))
    request
    (answer =>
      let service: () → {Throw Http.ApiError, Fail, State Nat, Emit Text} Http.Response := () => answer ()
      (Emit.toListIn (() => State.run count (() => Http.answer (_ => service ()) request))).snd.fst = count)
    byComputing
    (allowed => byComputing)
    (Http.Route.fixedKeeps _ _ _ _ _ byComputing, Http.Route.skips _ _ _ (rewrite looking), ())
