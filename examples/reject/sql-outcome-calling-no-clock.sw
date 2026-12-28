-- expect-error: E-TYPE-MISMATCH
-- A service that calls another one and never reads the clock, gone through as
-- one that reads it: its routes aren't found inside that, and the message names
-- the way to run it.
import Std (Fail, Http, Instant, List, Nat, SafeNat, Sql, Throw)
import Std.Http (ApiError, Client, Hole, Origin, Path, Request, Response, Route)
import Std.Http.Method (Get)

type House = { stock: List Nat }

def asked (api: Origin): {Client, Sql House, Fail, Throw ApiError} Response :=
  match Client.call Get api (Path.from "prices" |> .hole (Hole.nat "id")) 1 SafeNat with
    | Ok _ => Http.ok "sold"
    | Err _ => Fail.fail "no price"

def respond (api: Origin) (request: Request): {Client, Sql House, Fail, Throw ApiError} Response :=
  Http.Routes.respond [Route.fixed Get (Path.from "price") (() => asked api)] request

theorem everyRequest ∀ (rule: House → Prop) (house: House) (way: Sql.Way) (now: Instant) (answers: Client.Answers)
    (api: Origin) (request: Request)
    (before: rule house) (kept: Sql.keeps rule house way (Sql.outcomeCalling now answers (() => asked api))):
    Sql.keeps rule house way (Sql.outcomeCalling now answers (() => respond api request)) :=
  Http.Routes.everyHandler _ request
    (answer => Sql.keeps rule house way (Sql.outcomeCalling now answers (() => answer ())))
    (error => before)
    (Route.fixedHandles kept, ())
