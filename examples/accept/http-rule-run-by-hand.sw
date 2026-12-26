-- A rule of a whole service (`Http.Routes.everyRespond`) whose property runs
-- the routes' answer itself, with no type written for `answer ()`. What the
-- routes perform is then known only from the place `answer ()` stands in:
-- the bytes `Entropy.given` hands out and the database `Sql.outcome` runs
-- on, or the count `State.run` keeps. Both were refused (E-TYPE-MISMATCH), with an
-- error about the law's `holds` and `handler`, unless a `let` gave the answer
-- its type. (docs/guide, chapters 13 and 15; SW-8537)
import Std (Entropy, Fail, Http, List, Nat, Sql, State, Throw)
import Std.Http (ApiError, Hole, Path, Request, Response, Route)
import Std.Http.Method (Get, Post)

type Shop = { jobs: List Nat }

def Shop.Fine (shop: Shop): Prop := shop.jobs = shop.jobs

def respond (request: Request): {Entropy, Sql Shop, Fail, Throw ApiError} Response :=
  Http.Routes.respond [Route.fixed Get (Path.from "health") (() => Http.ok "up")] request

theorem staysFine ∀ (shop: Shop) (way: Sql.Way) (source: Entropy.Source) (request: Request) (before: shop.Fine):
    Sql.keeps Shop.Fine shop way (Sql.outcomeFrom source (() => respond request)) :=
  Http.Routes.everyRespond _ request
    (answer => Sql.keeps Shop.Fine shop way (Sql.outcome (() => Entropy.given source (() => answer ()))))
    before
    (allowed => before)
    (Route.fixedKeeps _ _ _ _ _ before, ())

def counting (request: Request): {Throw ApiError, Fail, State Nat} Response :=
  Http.Routes.respond
    [
      Route.fixed Get (Path.from "count") (() => Http.ok "${(State.get (): Nat)}"),
      Route.on Post (Path.from "count" |> .hole (Hole.nat "by")) (by =>
        State.put ((State.get (): Nat) + by)
        Http.ok "counted")
    ]
    request

theorem getChangesNothing ∀ (request: Request) (count: Nat)
    (looking: request.method = Get):
    (State.run count (() => Http.answer counting request)).fst = count :=
  Http.Routes.everyRespond _ request
    (answer => (State.run count (() => Http.answer (_ => answer ()) request)).fst = count)
    byComputing
    (allowed => byComputing)
    (Route.fixedKeeps _ _ _ _ _ byComputing, Route.skips _ _ _ (rewrite looking), ())
