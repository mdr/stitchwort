-- metrics: retry row_order: rescued
-- A service one of whose handlers catches a failure, `Fail.toResult (() =>
-- …)`, while the service's own row holds `Fail` too, and a fact about
-- every request to it with `_` for its routes. The row argument of
-- `Fail.toResult` holds `Fail` too, which its own type names already, so
-- it is given no order; the rest of the service is, and the routes are
-- found inside `respond` (SW-8287).
import Std (Emit, Fail, Http, Result, State, Throw)
import Std.Http (ApiError, Path, Request, Response, Route)
import Std.Http.Method (Get, Post)

def respond (request: Request): {Throw ApiError, Fail, State Nat, Emit Text} Response :=
  Http.Routes.respond
    [
      Route.fixed Post (Path.from "count") (() =>
        State.put ((State.get (): Nat) + 1)
        Emit.emit "counted"
        match Fail.toResult (() => if (State.get (): Nat) > 100 then Fail.fail "full" else 1) with
          | Ok n => Http.ok "done"
          | Err why => Http.ok why),
      Route.fixed Get (Path.from "count") (() => Http.ok "${(State.get (): Nat)}")
    ]
    request

theorem getChangesNothing ∀ (request: Request) (count: Nat)
    (looking: request.method = Get):
    (Emit.toListIn (() => State.run count (() => Http.answer respond request))).snd.fst = count :=
  Http.Routes.everyRespond _ request
    (answer =>
      let service: () → {Throw ApiError, Fail, State Nat, Emit Text} Response := () => answer ()
      (Emit.toListIn (() => State.run count (() => Http.answer (_ => service ()) request))).snd.fst = count)
    byComputing
    (allowed => byComputing)
    (Http.Route.skips _ _ _ (rewrite looking), Http.Route.fixedKeeps _ _ _ _ _ byComputing, ())
