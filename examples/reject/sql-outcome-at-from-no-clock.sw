-- expect-error: E-TYPE-MISMATCH
-- A service that makes tokens and never reads the clock, run as one that does
-- both: its routes aren't found inside that, and the message names the way to
-- run it.
import Std (Crypto, Entropy, Fail, Http, Instant, List, Nat, Option, Sql, Throw)
import Std.Http (ApiError, Path, Request, Response, Route)
import Std.Http.Method (Get)

type House = { stock: List Nat }

def respond (request: Request): {Entropy, Sql House, Fail, Throw ApiError} Response :=
  Http.Routes.respond
    [Route.fixed Get (Path.from "token") (() => Http.ok (Crypto.hex ((Entropy.bytes 16).orFail "no bytes")))]
    request

theorem everyRequest ∀ (rule: House → Prop) (house: House) (way: Sql.Way) (now: Instant) (source: Entropy.Source)
    (request: Request) (before: rule house):
    Sql.keeps rule house way (Sql.outcomeAtFrom now source (() => respond request)) :=
  Http.Routes.everyHandler _ request
    (answer => Sql.keeps rule house way (Sql.outcomeAtFrom now source (() => answer ())))
    (error => before)
    (Route.fixedHandles before, ())
