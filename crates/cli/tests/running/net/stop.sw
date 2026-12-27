-- The program `tests/running/net.rs` runs for what a stop finds a program in
-- the middle of: sending an answer nobody takes, a handler that computes for
-- longer than the stop allows, and a connection that is never answered.
import Std (Bytes, Duration, Fail, Http, IO, List, Nat, Net, Text, Throw)
import Std.Http (ApiError, Hole, Path, Route, Status)
import Std.Http.Method (Get)

-- Computes for far longer than any limit here, given a large enough `left`.
def busy: (left total: Nat) → Nat
  | 0, total => total
  | Succ left, total => busy left ((total * 31 + left) % 1000003)

-- 48,000,000 bytes: more than a connection holds unread, where the system
-- lets its buffers grow to 32 MB and more.
def big: Http.Response :=
  { Http.Response.empty Status.ok | body = Bytes.concat (List.replicate 48 (Text.repeat "x" 1000000).utf8) }

def routes: Http.Routes e := [
  Route.fixed Get (Path.from "big") (() => big),
  Route.on Get (Path.from "busy" |> .hole (Hole.nat "count")) (count => Http.ok "${busy count 0}")
]

-- The same service written as a function, for `Http.serveWith`.
def respond (request: Http.Request): {Throw ApiError} Http.Response := match request.path with
  | ["busy", count, .._] => Http.ok "${busy ((count.toNat).getOr 0) 0}"
  | _ => Http.ok "idle"

def settings: Http.Serve.Settings := { stopTime = Duration.ofSeconds 3 }

-- For what shouldn't depend on how fast the machine is.
def patient: Http.Serve.Settings := { stopTime = Duration.ofSeconds 60, sendTime = Duration.ofSeconds 60 }

-- Connects to `port` of this machine, where a test listens and never answers.
def connecting (port millis: Nat): {Net, IO} () :=
  IO.print "connecting to ${port}"
  match Net.connect ({ host = "127.0.0.1", port }, Duration.ofMillis millis) with
    | Ok _ => IO.print "connected"
    | Err Net.Error.TimedOut => IO.print "timed out"
    | Err _ => IO.print "failed"

def number (text: Text): Nat := text.toNat.getOr 0

def main(): {IO, Fail, Partial} () := match IO.args() with
  | ["routes"] => Http.serve (port := 0) routes (settings := settings)
  | ["patient"] => Http.serve (port := 0) routes (settings := patient)
  | ["function"] => Http.serveWith (port := 0) respond (settings := settings)
  | ["connect", port, millis] => Net.real (() => connecting (number port) (number millis))
  | ["connect", port, millis, "heeding"] =>
    Net.stopCleanly settings.stopTime
    Net.real (() => connecting (number port) (number millis))
  | _ => Fail.fail "which mode?"
