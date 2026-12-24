-- expect-error: E-TYPE-MISMATCH
-- A lemma about one handler, used for its route in a rule over the whole
-- service. The lemma's statement and the route's goal read the same, and
-- differ in how often the handler's answer was moved between two orders of
-- the same abilities. `bumpAnswer` is declared in `{Throw ApiError, Fail,
-- State Nat, Abort}`, where `Abort` sorts before `Fail`; a route holds it
-- in `{Throw ApiError, Fail | e}`, where it comes after; and the `let
-- service` puts it back and takes it out again. The message shows the
-- moves (SW-8045). Without `Abort` the two rows are one list and this
-- checks: `examples/accept/handler-lemma-fits-its-route.sw`.
import Std (Abort, Fail, Http, State, Throw)
import Std.Http (ApiError, Hole, Path, Request, Response, Route, Status)
import Std.Http.Method (Get, Post)

def bumpAnswer (by: Nat): {Throw ApiError, Fail, State Nat, Abort} Response :=
  if by == 0 then Http.refuse Status.conflict "zero" "nothing to add"
  State.put ((State.get (): Nat) + by)
  Http.ok "counted"

def respond (request: Request): {Throw ApiError, Fail, State Nat, Abort} Response :=
  Http.Routes.respond
    [
      Route.on Post (Path.from "count" |> .hole (Hole.nat "by")) (by => bumpAnswer by),
      Route.fixed Get (Path.from "count") (() => Http.ok "${(State.get (): Nat)}")
    ]
    request

theorem bumpGrows ∀ (request: Request) (count by: Nat):
    count ≤ (State.run count (() => Abort.toOption (() => Http.answer (_ => bumpAnswer by) request))).fst :=
  match by == 0 with
    | True => arithmetic
    | False => arithmetic

theorem respondGrows ∀ (request: Request) (count: Nat):
    count ≤ (State.run count (() => Abort.toOption (() => Http.answer respond request))).fst :=
  Http.Routes.everyRespond _ request
    (answer =>
      let service: () → {Throw ApiError, Fail, State Nat, Abort} Response := () => answer ()
      count ≤ (State.run count (() => Abort.toOption (() => Http.answer (_ => service ()) request))).fst)
    cases
    (allowed => cases)
    (
      Http.Route.onKeeps _ _ _ _ _ (by => bumpGrows request count by) (error bad => cases),
      Http.Route.fixedKeeps _ _ _ _ _ cases,
      ()
    )
