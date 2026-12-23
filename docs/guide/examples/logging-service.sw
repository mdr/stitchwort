-- Chapter 12: a service whose handlers perform an ability of their own.
import Std (Fail, Http, IO, List, Nat, Text, Throw)
import Std.Http (ApiError, Hole, Path, Response, Route)
import Std.Http.Method (Get)

-- begin log
ability Log where
  log: Text → {Log} ()

--| The lines a computation logs, beside its result.
def Log.toList (prog: () → {Log | e} r): {e} (List Text, r) :=
  handle prog() with
    | return x => ([], x)
    | Log.log line, k =>
      let (lines, result) := k ()
      ([line, ..lines], result)
-- end log

-- begin respond
def Paths.zone: Path Nat := Path.from "zones" |> .hole (Hole.nat "id")

def respond (request: Http.Request): {Throw ApiError, Fail, Log} Response :=
  Http.Routes.respond
    [
      Route.on Get Paths.zone (id =>
        Log.log "asked for zone ${id}"
        Http.ok "zone ${id}")
    ]
    request

test "what a request logs" :=
  Log.toList (() => Http.answer respond (Http.Test.get "/zones/2")) == (["asked for zone 2"], Http.ok "zone 2")
-- end respond

-- begin main
--| Runs a computation, printing each line it logs.
def Log.print (prog: () → {Log, IO | e} r): {IO | e} r :=
  handle prog() with
    | return x => x
    | Log.log line, k =>
      IO.print line
      k ()

def main(): {IO, Fail, Partial} () := Log.print (() => Http.serveWith respond)
-- end main
