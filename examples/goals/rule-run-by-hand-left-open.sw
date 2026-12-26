-- A rule of a whole service whose property runs the routes' answer itself,
-- `State.run count (() => … answer () …)`, with a route's proof left open:
-- the goal is that route's, with the abilities the routes turn out to have
-- (SW-8537, SW-8664).
import Std (Fail, Http, State, Throw)
import Std.Http (ApiError, Hole, Path, Request, Response, Route, Status)
import Std.Http.Method (Get, Post)

def bumpAnswer (by: Nat): {Throw ApiError, Fail, State Nat} Response :=
  if by == 0 then Http.refuse Status.conflict "zero" "nothing to add"
  State.put ((State.get (): Nat) + by)
  Http.ok "counted"

def respond (request: Request): {Throw ApiError, Fail, State Nat} Response :=
  Http.Routes.respond
    [
      Route.on Post (Path.from "count" |> .hole (Hole.nat "by")) (by => bumpAnswer by),
      Route.fixed Get (Path.from "count") (() => Http.ok "${(State.get (): Nat)}")
    ]
    request

theorem respondGrows ∀ (request: Request) (count: Nat):
    count ≤ (State.run count (() => Http.answer respond request)).fst :=
  Http.Routes.everyRespond _ request
    (answer => count ≤ (State.run count (() => Http.answer (_ => answer ()) request)).fst)
    cases
    (allowed => cases)
    (Http.Route.onKeeps _ _ _ _ _ (by => ?) (error bad => cases), Http.Route.fixedKeeps _ _ _ _ _ cases, ())
