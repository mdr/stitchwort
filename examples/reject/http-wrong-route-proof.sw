-- expect-error: E-TYPE-MISMATCH
-- The second route's proof is about the first route's handler: the error is at
-- the second. The body is checked again with what its rows turned out to be,
-- since at first the right proof of `asked` fails too, and that check got
-- further. (SW-8749)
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

def counted (count: Nat): Response := Http.ok "${count}"

def respond (api: Origin) (request: Request): {Client, Clock, Sql Shop, Fail, Throw ApiError} Response :=
  Http.Routes.respond
    [Route.on Post Paths.parts (count => asked api count), Route.on Get Paths.parts (count => counted count)]
    request

theorem everyRequest ∀ (rule: Shop → Prop) (api: Origin) (request: Request) (shop: Shop) (way: Sql.Way) (now: Instant)
    (answers: Client.Answers)
    (asks: ∀ (count: Nat) => Sql.keeps rule shop way
      (Sql.outcomeAt now (() => Client.given answers (() => asked api count)))) (before: rule shop):
    Sql.keeps rule shop way (Sql.outcomeAt now (() => Client.given answers (() => respond api request))) :=
  Http.Routes.everyHandler _ request
    (answer => Sql.keeps rule shop way (Sql.outcomeAt now (() => Client.given answers (() => answer ()))))
    (error => before)
    (Route.handles (count => asks count), Route.handles (count => asks count), ())
