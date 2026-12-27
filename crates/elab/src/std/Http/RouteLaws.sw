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
--| then `()`: [`Http.Route.onKeeps`] for a `Route.on` or a `Route.serving`
--| ([`Http.Route.onQuietKeeps`] where the path has no query and no body),
--| [`Http.Route.fixedKeeps`] for a `Route.fixed`,
--| [`Http.Route.skips`] for a route whose method can't be the request's,
--| and [`Http.Routes.underKeeps`] for routes spread in under a prefix.
--| [`Http.Route.onKeepsRead`] is for a rule that depends on what the path
--| read, and [`Http.Route.ownKeeps`] goes round the proof of the one route a
--| theorem is about. The goal of each is about that route's handler
--| alone, run as the service runs it.
--|
--| **A property that no refusal can break** needs less:
--| [`Http.Routes.everyHandler`] asks for one proof about refusals, and then
--| [`Http.Route.handles`] or [`Http.Route.fixedHandles`] for each route,
--| inside [`Http.Route.answersHandles`] for one that says what it answers.
--|
--| **A service whose handlers perform abilities of its own** (a count in
--| `State`) is a function from the request, and its fact is stated round
--| the handlers that run it. The law for it is
--| [`Http.Routes.everyRespond`]. Its property says what the service does
--| with the routes' answer: the fact, with the service's body in it and
--| `answer ()` where the routes were, inside the handlers that run it.
--| The abilities the routes perform are read from that place:
--| `(answer => (State.run count (() => Http.answer (_ => answer ()) request)).fst = count)`,
--| or for a service on a database
--| `(answer => Sql.keeps rule start way (Sql.outcome (() => answer ())))`,
--| with [`Sql.outcomeAt`], [`Sql.outcomeFrom`] or [`Sql.outcomeAtFrom`]
--| for one that reads the clock, asks for random bytes, or both. A longer
--| body can be a `let` of a thunk before the fact
--| ([`Http.Tests.countingGetChangesNothing`] has one), with the service's
--| own type written on it: no handler is round a `let` to say it.
--|
--| **Each route's goal** is about its handler as the service answers it,
--| so a lemma about a handler stated apart (`… Http.answer (_ => add by)
--| request …` for a handler `add` with a written row) is its route's proof.
--| That rests on the two rows being one list: abilities that only stop
--| (`Throw`, `Fail`) sort first in a written row, where the routes' row
--| has them. A service whose row holds another such ability sorting
--| before them (`Abort`) has its handlers moved between two orders, and
--| there a lemma about a handler that decides something (an `if`, a
--| `match` on what it read) doesn't fit: the mismatch shows the moves as
--| `(add by as {…})`, and the route's goal is proved in place.
--|
--| With it, `_` for the routes finds the list inside the service, in
--| whatever order its handlers perform their abilities, and whether or not
--| one of them catches a failure itself (`Fail.toResult (() => …)`). A
--| list with a name can be given to the law instead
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
  --| `answers`: `holds` of the handler, where the request fits the route; `refuses`: of the refusal, where the
  --| request's query or body doesn't read.
  | Kept
      (answers: ∀ (takes: route.takes request.method = True) (run: ()
    → {Throw Http.ApiError, Fail | e} Http.Response) (fits: route.run request = Fits run) => holds (() => run ()))
      (refuses: ∀ (takes: route.takes request.method = True) (error: Http.ApiError) (refused: route.run request
    = Refused error) => holds (() => Throw.throw error))

--| [`Http.Route.onKeepsRead`] with the refusal as the path gave it: a route
--| made by [`Http.Route.on`] keeps a property that holds of its handler, for
--| the value the path read from this request, and of every refusal its path
--| gives for this request. For a property that needs more of a refusal than
--| its status.
theorem Http.Route.onKeepsRefused ∀ [e: Effect.Effects] [says: List Http.Route.Answer] (method: Http.Method)
    (path: Http.Path a) (handler: a → {Throw Http.ApiError, Fail | e} Http.Response) (request: Http.Request)
    (holds: (() → {Throw Http.ApiError, Fail | e} Http.Response) → Prop)
    (answers: ∀ (value: a) (read: path.read request request.path = Fits (value, [])) => holds (() => handler value))
    (refuses: ∀ (error: Http.ApiError) (refused: path.read request request.path = Refused error) => holds (() =>
      Throw.throw error)):
    Http.Route.Keeps e (Http.Route.described method path handler says) request holds :=
  Http.Route.Keeps.Kept
    (takes run fits =>
      match read: path.read request request.path, fits with
        | Fits (value, []), fits =>
          rewrite <- Option.someInjective (Eq.cong Http.Fit.found fits) then answers value read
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

--| [`Http.Route.onKeeps`], and the handler's proof is told that the path
--| read its value from this request. For a rule that depends on what was
--| asked: that a request which isn't the one to settle invoice 7 leaves it
--| unsettled, say, with that request described by the path itself,
--| `Paths.settle.read request request.path ≠ Fits (7, [])`.
theorem Http.Route.onKeepsRead ∀ [e: Effect.Effects] [says: List Http.Route.Answer] (method: Http.Method)
    (path: Http.Path a) (handler: a → {Throw Http.ApiError, Fail | e} Http.Response) (request: Http.Request)
    (holds: (() → {Throw Http.ApiError, Fail | e} Http.Response) → Prop)
    (answers: ∀ (value: a) (read: path.read request request.path = Fits (value, [])) => holds (() => handler value))
    (refuses: ∀ (error: Http.ApiError) (bad: error.status.code = 400) => holds (() => Throw.throw error)):
    Http.Route.Keeps e (Http.Route.described method path handler says) request holds :=
  Http.Route.onKeepsRefused method path handler request holds answers (error refused =>
    refuses error (rewrite path.refusesBadly request request.path error refused))

--| A route made by [`Http.Route.on`] keeps a property that holds of its
--| handler, whatever the path's holes held, and of every refusal with
--| status 400: all a path refuses with (a query parameter or a body that
--| doesn't read). `answers` is about `handler value` as the service runs
--| it, so a handler that throws or fails is covered by what `holds` says
--| of a thunk that does. For "never answered 201 but by this route", the
--| second proof is `(error bad made => arithmetic)`.
theorem Http.Route.onKeeps ∀ [e: Effect.Effects] [says: List Http.Route.Answer] (method: Http.Method)
    (path: Http.Path a) (handler: a → {Throw Http.ApiError, Fail | e} Http.Response) (request: Http.Request)
    (holds: (() → {Throw Http.ApiError, Fail | e} Http.Response) → Prop)
    (answers: ∀ (value: a) => holds (() => handler value))
    (refuses: ∀ (error: Http.ApiError) (bad: error.status.code = 400) => holds (() => Throw.throw error)):
    Http.Route.Keeps e (Http.Route.described method path handler says) request holds :=
  Http.Route.onKeepsRead method path handler request holds (value read => answers value) refuses

--| A path that refuses nothing: one of fixed segments, segment holes and
--| the request itself, with no query parameter and no body. A request it
--| doesn't fit is another route's. Proved for a path as it was built:
--| [`Http.FixedPath.holeQuiet`] for `Path.from … |> .hole h`, then
--| [`Http.Path.atQuiet`] and [`Http.Path.holeQuiet`] for each `.at` and
--| `.hole` after it.
type Http.Path.Quiet (a: Type) (path: Http.Path a): Prop =
  | Silent
      (never: ∀ (request: Http.Request) (segments: List Text) (error: Http.ApiError) => path.read request segments
    ≠ Refused error)

--| Two paths that refuse nothing, joined, refuse nothing.
theorem Http.Path.joinQuiet ∀ (first: Http.Path a) (second: Http.Path b) (combine: a → b → c) (split: c → (a, b))
    (firstQuiet: Http.Path.Quiet a first)
    (secondQuiet: Http.Path.Quiet b second):
    Http.Path.Quiet c (Http.Path.join first second combine split) :=
  match firstQuiet, secondQuiet with
    | Http.Path.Quiet.Silent firstNever, Http.Path.Quiet.Silent secondNever =>
      Http.Path.Quiet.Silent (request segments error refused =>
        match one: first.read request segments, refused with
          | Fits (left, rest), refused =>
            match two: second.read request rest, refused with
              | Fits _, refused => cases
              | Refused found, refused => (secondNever request rest found two).impossible
              | NoFit, refused => cases
          | Refused found, refused => (firstNever request segments found one).impossible
          | NoFit, refused => cases)

--| A fixed path refuses nothing.
theorem Http.FixedPath.pathQuiet ∀ (path: Http.FixedPath): Http.Path.Quiet () path.path :=
  Http.Path.Quiet.Silent (Http.FixedPath.readsNeverRefuses path)

--| A segment hole refuses nothing.
theorem Http.Path.ofHoleQuiet ∀ (hole: Http.Hole a): Http.Path.Quiet a (Http.Path.ofHole hole) :=
  Http.Path.Quiet.Silent (Http.Hole.readsSegmentNeverRefuses hole)

--| The request itself refuses nothing.
theorem Http.Path.ofRequestQuiet: Http.Path.Quiet Http.Request Http.Path.ofRequest :=
  Http.Path.Quiet.Silent (request segments error refused => cases)

--| `Path.from "zones" |> .hole (Hole.nat "id")` refuses nothing.
theorem Http.FixedPath.holeQuiet ∀ (path: Http.FixedPath) (hole: Http.Hole a): Http.Path.Quiet a (path.hole hole) :=
  Http.Path.joinQuiet _ _ _ _ (Http.FixedPath.pathQuiet path) (Http.Path.ofHoleQuiet hole)

--| `Path.from "echo" |> .request` refuses nothing.
theorem Http.FixedPath.requestQuiet ∀ (path: Http.FixedPath): Http.Path.Quiet Http.Request path.request :=
  Http.Path.joinQuiet _ _ _ _ (Http.FixedPath.pathQuiet path) Http.Path.ofRequestQuiet

--| A fixed segment after a path that refuses nothing refuses nothing.
theorem Http.Path.atQuiet ∀ (path: Http.Path a) (segment: Text)
    [auto whole: Http.Link.segmentFaults segment = []]
    (quiet: Http.Path.Quiet a path):
    Http.Path.Quiet a (path.at segment) :=
  Http.Path.joinQuiet _ _ _ _ quiet (Http.FixedPath.pathQuiet (Http.Path.from segment))

--| One more segment hole after a path that refuses nothing refuses nothing.
theorem Http.Path.holeQuiet ∀ (path: Http.Path a) (hole: Http.Hole b)
    (quiet: Http.Path.Quiet a path):
    Http.Path.Quiet (a, b) (path.hole hole) :=
  Http.Path.joinQuiet _ _ _ _ quiet (Http.Path.ofHoleQuiet hole)

--| The request itself after a path that refuses nothing refuses nothing.
theorem Http.Path.requestQuiet ∀ (path: Http.Path a)
    (quiet: Http.Path.Quiet a path):
    Http.Path.Quiet (a, Http.Request) path.request :=
  Http.Path.joinQuiet _ _ _ _ quiet Http.Path.ofRequestQuiet

--| [`Http.Route.onKeeps`] for a path that refuses nothing
--| ([`Http.Path.Quiet`]: segments and segment holes only): the route
--| keeps a property that holds of its handler, with nothing to say of
--| refusals. `Http.Route.onQuietKeeps _ _ _ _ _ (Http.FixedPath.holeQuiet _ _) (id => …)`.
theorem Http.Route.onQuietKeeps ∀ [e: Effect.Effects] [says: List Http.Route.Answer] (method: Http.Method)
    (path: Http.Path a) (handler: a → {Throw Http.ApiError, Fail | e} Http.Response)
    (request: Http.Request) (holds: (() → {Throw Http.ApiError, Fail | e} Http.Response) → Prop)
    (quiet: Http.Path.Quiet a path) (answers: ∀ (value: a) => holds (() => handler value)):
    Http.Route.Keeps e (Http.Route.described method path handler says) request holds :=
  match quiet with
    | Http.Path.Quiet.Silent never =>
      Http.Route.onKeepsRefused method path handler request holds (value read => answers value) (error refused =>
        (never request request.path error refused).impossible)

--| A route under a prefix ([`Http.Route.under`]) keeps a property the
--| route keeps for the request with any address in place of its own: the
--| route sees the request with the prefix taken off.
theorem Http.Route.underKeeps ∀ [e: Effect.Effects]
    (route: Http.Route e)
    (prefix: Text) (request: Http.Request) (holds: (() → {Throw Http.ApiError, Fail | e} Http.Response) → Prop)
    (kept: ∀ (rest: List Text) => Http.Route.Keeps e route { request | path = rest } holds):
    Http.Route.Keeps e (route.under prefix) request holds :=
  Http.Route.Keeps.Kept
    (takes run fits =>
      match request.path, fits with
        | [first, ..rest], fits =>
          match first == prefix, fits with
            | True, fits =>
              match kept rest with
                | Http.Route.Keeps.Kept answers refuses => answers takes run fits
            | False, fits => cases
        | [], fits => cases)
    (takes error refused =>
      match request.path, refused with
        | [first, ..rest], refused =>
          match first == prefix, refused with
            | True, refused =>
              match kept rest with
                | Http.Route.Keeps.Kept answers refuses => refuses takes error refused
            | False, refused => cases
        | [], refused => cases)

--| Routes under a prefix ([`Http.Routes.under`]) keep a property that
--| each of them keeps for the request with any address in place of its
--| own. In the proofs for a list with `..admin.under "admin"` in it, this
--| is the proof for the spread: `Http.Routes.underKeeps admin "admin" _ _
--| (rest => (…, …, ()))`, last in the tuple where the spread is last.
theorem Http.Routes.underKeeps ∀ [e: Effect.Effects]
    (routes: Http.Routes e)
    (prefix: Text) (request: Http.Request) (holds: (() → {Throw Http.ApiError, Fail | e} Http.Response) → Prop)
    (kept: ∀ (rest: List Text) => List.All (route => Http.Route.Keeps e route { request | path = rest } holds) routes):
    List.All (route => Http.Route.Keeps e route request holds) (routes.under prefix) :=
  match routes, kept with
    | [], kept => ()
    | [route, ..others], kept =>
      Both
        (Http.Route.underKeeps route prefix request holds (rest => (kept rest).left))
        (Http.Routes.underKeeps others prefix request holds (rest => (kept rest).right))

--| Proofs for two lists of routes are proofs for one after the other:
--| for a spread that isn't last, `[..first, ..second]`.
theorem Http.Routes.appendKeeps ∀ [e: Effect.Effects]
    (first second: Http.Routes e)
    (request: Http.Request) (holds: (() → {Throw Http.ApiError, Fail | e} Http.Response) → Prop)
    (firstKept: List.All (route => Http.Route.Keeps e route request holds) first)
    (secondKept: List.All (route => Http.Route.Keeps e route request holds) second):
    List.All (route => Http.Route.Keeps e route request holds) (first ++ second) :=
  match first, firstKept with
    | [], firstKept => secondKept
    | [route, ..others], firstKept =>
      Both firstKept.left (Http.Routes.appendKeeps others second request holds firstKept.right secondKept)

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
--| For a service `respond` declared with a written row, say
--| `{Throw Http.ApiError, Fail, State Nat}`, and a theorem about
--| `State.run count (() => Http.answer respond request)`, `holds` is
--| `answer =>`, then the theorem's statement with `(_ => answer ())` where
--| it has `respond`. A longer body than `answer ()` can be a `let service`
--| before the statement, of the type
--| `() → {Throw Http.ApiError, Fail, State Nat} Http.Response`. That type
--| is written out: it is what says the routes perform the service's
--| abilities. Without it nothing does, `holds` is read as a property of
--| routes that perform none, and the routes (`_`) aren't found.
--| [`Http.Tests.countingGetChangesNothing`] is one, checked.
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

--| What [`Http.Routes.everyHandler`] asks of one route: that it keeps `holds`
--| ([`Http.Route.Keeps`]) once `holds` is known of every refusal. Proved for
--| a route as it was written by [`Http.Route.handles`],
--| [`Http.Route.handlesRead`] and [`Http.Route.fixedHandles`]. Any other proof
--| of `Keeps` becomes one with the constructor:
--| `Http.Route.Handles.Given (_ => Http.Route.skips _ _ _ other)`.
-- A type and not a definition, so that a proof's `holds` is found from the
-- goal at once: unfolded, the first thing compared would be `holds` applied to
-- a refusal, which says nothing of `holds` itself.
type Http.Route.Handles (e: Effect.Effects) (route: Http.Route e)
    (request: Http.Request) (holds: (() → {Throw Http.ApiError, Fail | e} Http.Response) → Prop): Prop =
  | Given
      (keeps: (∀ (error: Http.ApiError) => holds (() => Throw.throw error)) → Http.Route.Keeps e route request holds)

--| A route made by [`Http.Route.on`] or [`Http.Route.serving`]: `answers` is a
--| proof about its handler, whatever the path's holes held.
--| `Http.Route.handles (booking => …)`.
--|
--| A `Route.serving` writes a response from what its handler gives, so for
--| `Route.serving Desk.book booked` the goal is about
--| `Desk.book.write (booked booking)`. For a rule about the database that
--| makes no difference, and the proof is the handler's own under
--| [`Sql.keepsMapAnswer`], or [`Sql.StepsCalling.mapAnswer`] and its like for one
--| that is followed step by step.
--|
--| Where the route goes on with `|> .answers "text/csv"`, this proof goes
--| inside [`Http.Route.answersHandles`], and with `|> .answersBytes …` inside
--| [`Http.Route.answersBytesHandles`].
theorem Http.Route.handles ∀ [e: Effect.Effects] [method: Http.Method] [path: Http.Path a]
    [says: List Http.Route.Answer] [handler: a → {Throw Http.ApiError, Fail | e} Http.Response] [request: Http.Request]
    [holds: (() → {Throw Http.ApiError, Fail | e} Http.Response) → Prop]
    (answers: ∀ (value: a) => holds (() => handler value)):
    Http.Route.Handles e (Http.Route.described method path handler says) request holds :=
  Http.Route.Handles.Given (refused =>
    Http.Route.onKeeps method path handler request holds answers (error bad => refused error))

--| [`Http.Route.handles`], and the proof is told that the path read the value
--| from this request, as in [`Http.Route.onKeepsRead`]:
--| `Http.Route.handlesRead (id read => …)`.
theorem Http.Route.handlesRead ∀ [e: Effect.Effects] [method: Http.Method] [path: Http.Path a]
    [says: List Http.Route.Answer] [handler: a → {Throw Http.ApiError, Fail | e} Http.Response] [request: Http.Request]
    [holds: (() → {Throw Http.ApiError, Fail | e} Http.Response) → Prop]
    (answers: ∀ (value: a) (read: path.read request request.path = Fits (value, [])) => holds (() => handler value)):
    Http.Route.Handles e (Http.Route.described method path handler says) request holds :=
  Http.Route.Handles.Given (refused =>
    Http.Route.onKeepsRead method path handler request holds answers (error bad => refused error))

--| [`Http.Route.handles`] for a route made by [`Http.Route.fixed`], whose
--| path has no holes.
theorem Http.Route.fixedHandles ∀ [e: Effect.Effects] [method: Http.Method] [path: Http.FixedPath]
    [handler: () → {Throw Http.ApiError, Fail | e} Http.Response] [request: Http.Request]
    [holds: (() → {Throw Http.ApiError, Fail | e} Http.Response) → Prop] (answers: holds (() => handler ())):
    Http.Route.Handles e (Http.Route.fixed method path handler) request holds :=
  Http.Route.Handles.Given (refused => Http.Route.fixedKeeps method path handler request holds answers)

--| [`Http.Routes.underKeeps`] for [`Http.Routes.everyHandler`]: the proof for
--| routes spread in under a prefix.
theorem Http.Routes.underHandles ∀ [e: Effect.Effects]
    (routes: Http.Routes e)
    (prefix: Text) (request: Http.Request) (holds: (() → {Throw Http.ApiError, Fail | e} Http.Response) → Prop)
    (kept: ∀ (rest: List Text) => List.All
      (route => Http.Route.Handles e route { request | path = rest } holds)
      routes):
    List.All (route => Http.Route.Handles e route request holds) (routes.under prefix) :=
  match routes, kept with
    | [], kept => ()
    | [route, ..others], kept =>
      Both
        (Http.Route.Handles.Given (refused =>
          Http.Route.underKeeps route prefix request holds (rest =>
            match (kept rest).left with
              | Http.Route.Handles.Given keeps => keeps refused)))
        (Http.Routes.underHandles others prefix request holds (rest => (kept rest).right))

--| A route that says of its answers what a description of the service should
--| have ([`Http.Route.answers`]) keeps what it kept before: it is said to
--| [`Http.OpenApi.document`] alone, and the handler is the same.
--| `Http.Route.answersKeeps (Http.Route.onKeeps _ _ _ _ _ …)`.
theorem Http.Route.answersKeeps ∀ [e: Effect.Effects]
    [route: Http.Route e]
    [contentType: Text] [request: Http.Request] [holds: (() → {Throw Http.ApiError, Fail | e} Http.Response) → Prop]
    (kept: Http.Route.Keeps e route request holds):
    Http.Route.Keeps e (route.answers contentType) request holds :=
  match kept with | Http.Route.Keeps.Kept answers refuses => Http.Route.Keeps.Kept answers refuses

--| [`Http.Route.answersKeeps`] for a route that answers in bytes
--| ([`Http.Route.answersBytes`]).
theorem Http.Route.answersBytesKeeps ∀ [e: Effect.Effects]
    [route: Http.Route e]
    [contentType: Text] [request: Http.Request] [holds: (() → {Throw Http.ApiError, Fail | e} Http.Response) → Prop]
    (kept: Http.Route.Keeps e route request holds):
    Http.Route.Keeps e (route.answersBytes contentType) request holds :=
  match kept with | Http.Route.Keeps.Kept answers refuses => Http.Route.Keeps.Kept answers refuses

--| The proof for a route with `|> .answers "text/csv"` after it, from the
--| proof for the route without: `Http.Route.answersHandles (Http.Route.handles (name => …))`.
theorem Http.Route.answersHandles ∀ [e: Effect.Effects]
    [route: Http.Route e]
    [contentType: Text] [request: Http.Request] [holds: (() → {Throw Http.ApiError, Fail | e} Http.Response) → Prop]
    (handled: Http.Route.Handles e route request holds):
    Http.Route.Handles e (route.answers contentType) request holds :=
  match handled with
    | Http.Route.Handles.Given keeps => Http.Route.Handles.Given (refused => Http.Route.answersKeeps (keeps refused))

--| [`Http.Route.answersHandles`] for a route with `|> .answersBytes "application/pdf"`
--| after it.
theorem Http.Route.answersBytesHandles ∀ [e: Effect.Effects]
    [route: Http.Route e]
    [contentType: Text] [request: Http.Request] [holds: (() → {Throw Http.ApiError, Fail | e} Http.Response) → Prop]
    (handled: Http.Route.Handles e route request holds):
    Http.Route.Handles e (route.answersBytes contentType) request holds :=
  match handled with
    | Http.Route.Handles.Given keeps =>
      Http.Route.Handles.Given (refused => Http.Route.answersBytesKeeps (keeps refused))

--| Routes that keep a property once it is known of every refusal keep it,
--| when it is.
theorem Http.Routes.handlesKeep ∀ [e: Effect.Effects]
    (routes: Http.Routes e)
    (request: Http.Request) (holds: (() → {Throw Http.ApiError, Fail | e} Http.Response) → Prop)
    (refused: ∀ (error: Http.ApiError) => holds (() => Throw.throw error))
    (each: List.All (route => Http.Route.Handles e route request holds) routes):
    List.All (route => Http.Route.Keeps e route request holds) routes :=
  match routes, each with
    | [], each => ()
    | [route, ..others], each =>
      Both
        (match each.left with
          | Http.Route.Handles.Given keeps => keeps refused)
        (Http.Routes.handlesKeep others request holds refused each.right)

--| [`Http.Routes.everyRespond`] for a property that no refusal can break, such
--| as a rule about the database, which a refusal leaves as it was. One proof,
--| `refused`, then does for the library's 404 and 405 and for every address,
--| query or body that doesn't read, and each route's proof is about its
--| handler and nothing else:
--|
--|     Http.Routes.everyHandler _ request
--|       (answer => Sql.keeps rule shop way (Sql.outcome (() => answer ())))
--|       (error => before)
--|       (Http.Route.handles (booking => …), Http.Route.fixedHandles …, ())
--|
--| There is one proof for each route in the list's order, then `()`. State the
--| theorem for any `rule`, with what it needs of each handler that writes as
--| its hypotheses: a second rule about the service then costs those facts, and
--| no second walk over the routes. Chapter 15 of the guide has one,
--| `everyRequest`.
theorem Http.Routes.everyHandler ∀ (routes: Http.Routes e) (request: Http.Request)
    (holds: (() → {Throw Http.ApiError, Fail | e} Http.Response) → Prop)
    (refused: ∀ (error: Http.ApiError) => holds (() => Throw.throw error))
    (each: List.All (route => Http.Route.Handles e route request holds) routes):
    holds (() => Http.Routes.respondUnchecked routes request) :=
  Http.Routes.everyRespond routes request holds
    (refused _)
    (allowed => refused _)
    (Http.Routes.handlesKeep routes request holds refused each)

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
    (Http.Route.onKeeps _ _ _ _ _ (wanted => byComputing) (error bad => byComputing), ())

--| A route keeps a property it keeps whenever it takes the request's
--| method: the proof for the one route a theorem is about, which may use
--| that the request's method is the route's ([`Http.Route.takesOwn`]).
theorem Http.Route.takenKeeps ∀ [e: Effect.Effects]
    (route: Http.Route e)
    (request: Http.Request) (holds: (() → {Throw Http.ApiError, Fail | e} Http.Response) → Prop)
    (kept: ∀ (takes: route.takes request.method = True) => Http.Route.Keeps e route request holds):
    Http.Route.Keeps e route request holds :=
  Http.Route.Keeps.Kept
    (takes run fits => match kept takes with | Http.Route.Keeps.Kept answers refuses => answers takes run fits)
    (takes error refused =>
      match kept takes with | Http.Route.Keeps.Kept answers refuses => refuses takes error refused)

--| A route that isn't a `Get` route takes only requests written with its
--| own method's name.
theorem Http.Route.takesOwn ∀ (route: Http.Route e) (method: Http.Method)
    (takes: route.takes method = True)
    (notGet: route.method.name ≠ "GET"):
    method.name = route.method.name :=
  match (Bool.orReads _ _).forward takes with
    | Inl own => (DecEq.sound own).flipped
    | Inr head => (notGet (DecEq.sound ((Bool.andReads _ _).forward head).right)).impossible

--| The proof for the one route a theorem is about: a route that isn't a
--| `Get` route keeps a property it keeps for requests written with its
--| own method's name. In "nothing but a POST is answered 201", the
--| creating route's proof is
--| `Http.Route.ownKeeps _ _ _ (own => Http.Route.onKeeps _ _ _ _ _ (note made => own) …)`.
theorem Http.Route.ownKeeps ∀ [e: Effect.Effects]
    (route: Http.Route e)
    (request: Http.Request) (holds: (() → {Throw Http.ApiError, Fail | e} Http.Response) → Prop)
    [auto notGet: (route.method.name == "GET") = False]
    (kept: ∀ (own: request.method.name = route.method.name) => Http.Route.Keeps e route request holds):
    Http.Route.Keeps e route request holds :=
  Http.Route.takenKeeps route request holds (takes =>
    kept
      (Http.Route.takesOwn route request.method takes (same =>
        Bool.trueNotFalse (Eq.trans (Text.beqOfEq _ _ same).flipped notGet))))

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

--| A service that keeps the number a path holds.
def Http.Tests.keeping (request: Http.Request): {Throw Http.ApiError, Fail, State Nat} Http.Response :=
  Http.Routes.respond
    [
      Http.Route.fixed Http.Method.Get (Http.Path.from "kept") (() => Http.ok "${(State.get (): Nat)}"),
      Http.Route.on Http.Method.Post (Http.Path.from "kept" |> .hole (Http.Hole.nat "number")) (number =>
        State.put number
        Http.noContent)
    ]
    request

--| The number kept becomes 7 only by a request whose path reads as 7: a
--| fact that needs to know where the handler's number came from
--| ([`Http.Route.handlesRead`]). A refusal keeps the number there was.
theorem Http.Tests.keepsWhatWasAsked ∀ (request: Http.Request) (kept: Nat)
    (before: kept ≠ 7)
    (other: (Http.Path.from "kept" |> .hole (Http.Hole.nat "number")).read request request.path ≠ Fits (7, [])):
    (State.run kept (() => Http.answer Http.Tests.keeping request)).fst ≠ 7 :=
  Http.Routes.everyHandler _ request
    (answer =>
      let service: () → {Throw Http.ApiError, Fail, State Nat} Http.Response := () => answer ()
      (State.run kept (() => Http.answer (_ => service ()) request)).fst ≠ 7)
    (error => before)
    (
      Http.Route.fixedHandles before,
      Http.Route.handlesRead (number read seven => other (rewrite <- seven then read)),
      ()
    )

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
