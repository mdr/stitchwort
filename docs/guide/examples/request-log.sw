-- Chapter 12: a line in the log for each request.
import Std (Clock, Fail, Http, Instant, IO, Nat, Throw)
import Std.Http (ApiError, Hole, Path, Response, Route, Status)
import Std.Http.Method (Get)

def zone (id: Nat): {Throw ApiError, Fail} Response :=
  if id > 3 then Http.refuse Status.notFound "no_such_zone" "zones are numbered 1 to 3"
  if id == 3 then Fail.fail "the rate table has no zone 3"
  Http.ok "zone ${id}"

def routes: Http.Routes e := [Route.on Get (Path.from "zones" |> .hole (Hole.nat "id")) zone]

-- begin logged
--| Answers by the routes, and prints a line saying what was asked, how it
--| ended and how long it took.
def logged (request: Http.Request): {Clock, IO} Response :=
  let start := Clock.elapsed ()
  let outcome := Http.outcome routes.respond request
  IO.print "${Clock.now ()} ${outcome.line request ((Clock.elapsed ()).since start)}"
  outcome.response

def main(): {IO, Fail, Partial} () :=
  Clock.real (() => Http.serveWith logged (unread := refused => IO.print "${Clock.now ()} ${refused.line}"))
-- end logged

-- begin logged-test
test "a line for each request, with why one was refused or failed" :=
  let morning := Instant.ofSeconds 1798275600
  let (lines, _) := IO.simulate [] (() =>
    Clock.fixed morning (() =>
      [Http.Test.get "/zones/2?token=s3cret", Http.Test.get "/zones/9", Http.Test.get "/zones/3"].map (request =>
        (logged request).status.code)))
  lines
    == ["2026-12-26T09:00:00Z 200 GET /zones/2 in 0 ms", "2026-12-26T09:00:00Z 404 GET /zones/9 in 0 ms: no_such_zone",
      "2026-12-26T09:00:00Z 500 GET /zones/3 in 0 ms: the rate table has no zone 3"]
-- end logged-test
