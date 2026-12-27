-- The routes of a service written out in the use of `Http.Routes.everyHandler`,
-- not found with `_`. The list is read before the property, so what the handlers
-- perform is an open row by then, `{Fail, Throw ApiError, Client, Clock, Sql Shop | …}`,
-- and the rest comes to nothing. A move of `answer ()` out of the open row is
-- another term than one out of the closed row, which shows for a handler that
-- can't be computed, such as one whose calls aren't counted: `asks` was refused
-- with two types printed alike. (SW-8745, as SW-8537)
import Std (Clock, Fail, Http, Instant, List, Nat, SafeNat, Sql, Text, Throw)
import Std.Http (ApiError, Client, Hole, Origin, Path, Request, Response, Route)
import Std.Http.Method (Get, Post)

type Shop = { sizes: List Nat }

def Paths.parts: Path Nat := Path.from "parts" |> .hole (Hole.nat "count")

--| Asks for each part. How many calls it makes isn't known.
def asked (api: Origin) (count: Nat): {Client, Clock, Sql Shop, Fail, Throw ApiError} Response := match count with
  | 0 => Http.ok "done"
  | Succ rest =>
    let _ := Client.call Get api Paths.parts rest SafeNat
    asked api rest

def respond (api: Origin) (request: Request): {Client, Clock, Sql Shop, Fail, Throw ApiError} Response :=
  Http.Routes.respond [Route.on Post Paths.parts (count => asked api count)] request

theorem everyRequest ∀ (rule: Shop → Prop) (api: Origin) (request: Request) (shop: Shop) (way: Sql.Way) (now: Instant)
    (answers: Client.Answers)
    (asks: ∀ (count: Nat) => Sql.keeps rule shop way
      (Sql.outcomeAt now (() => Client.given answers (() => asked api count)))) (before: rule shop):
    Sql.keeps rule shop way (Sql.outcomeAt now (() => Client.given answers (() => respond api request))) :=
  Http.Routes.everyHandler
    [Route.on Post Paths.parts (count => asked api count)]
    request
    (answer => Sql.keeps rule shop way (Sql.outcomeAt now (() => Client.given answers (() => answer ()))))
    (error => before)
    (Route.handles (count => asks count), ())
