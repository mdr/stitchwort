-- Chapter 13: a rule over every request of a service that keeps state,
-- by `Http.Routes.everyRespond`. The first route's proof is the lemma
-- about its handler, `bumpGrows`.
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

-- begin rule
theorem bumpGrows ∀ (request: Request) (count by: Nat):
    count ≤ (State.run count (() => Http.answer (_ => bumpAnswer by) request)).fst :=
  match by == 0 with
    | True => arithmetic
    | False => arithmetic

theorem respondGrows ∀ (request: Request) (count: Nat):
    count ≤ (State.run count (() => Http.answer respond request)).fst :=
  Http.Routes.everyRespond _ request
    (answer =>
      let service: () → {Throw ApiError, Fail, State Nat} Response := () => answer ()
      count ≤ (State.run count (() => Http.answer (_ => service ()) request)).fst)
    cases
    (allowed => cases)
    (
      Http.Route.onKeeps _ _ _ _ _ (by => bumpGrows request count by) (error bad => cases),
      Http.Route.fixedKeeps _ _ _ _ _ cases,
      ()
    )
-- end rule
