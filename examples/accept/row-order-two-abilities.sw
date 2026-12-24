-- metrics: retry row_order: rescued
-- A service whose handlers perform two abilities of their own, `State`
-- before `Emit`, and a fact about every request to it, with `_` for its
-- routes. The law's row is the one written on `service`, sorted (`Emit
-- Text, State Nat`); the routes' row is worked out from the handlers, and
-- comes out in the same order whichever ability a handler performs first,
-- so the routes are found inside `respond` (SW-7986).
import Std (Emit, Fail, Http, State, Throw, List)
import Std.Http (ApiError, Path, Request, Response, Route)
import Std.Http.Method (Get, Post)

def respond (request: Request): {Throw ApiError, Fail, State Nat, Emit Text} Response :=
  Http.Routes.respond
    [
      Route.fixed Post (Path.from "count") (() =>
        State.put ((State.get (): Nat) + 1)
        Emit.emit "counted"
        Http.ok "done"),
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
