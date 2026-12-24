-- The program `tests/running/net.rs` runs for `Net.connect`: it listens on
-- 127.0.0.1 at a port the system picks and connects to itself, by address
-- and by name (the system holds a caller in the listener's queue until
-- `accept` takes it, so one program can be both ends), then asks for each
-- failure that needs no other machine. It reaches nothing but this one.
import Std (Bytes, Duration, Host, IO, List, Listener, Net, Socket)
import Std.Net.Interface (Loopback)
import Std.Net.Received (Arrived, Closed, TimedOut)

def name: (error: Net.Error) → Text
  | Net.Error.PortInUse => "PortInUse"
  | Net.Error.NotAllowed => "NotAllowed"
  | Net.Error.Stopping => "Stopping"
  | Net.Error.PeerGone => "PeerGone"
  | Net.Error.TooSlow => "TooSlow"
  | Net.Error.Stale => "Stale"
  | Net.Error.TooMany => "TooMany"
  | Net.Error.NoSuchName => "NoSuchName"
  | Net.Error.Refused => "Refused"
  | Net.Error.TimedOut => "TimedOut"
  | Net.Error.Other why => "Other: ${why}"

-- Long, so that a busy machine, or a resolver that has to give up on a
-- name, doesn't run it out.
def limit: Duration := Duration.ofSeconds 30

def heard: (answer: Result Net.Received Net.Error) → Text
  | Ok (Arrived bytes) => bytes.toTextLossy
  | Ok Closed => "closed"
  | Ok TimedOut => "nothing"
  | Err error => name error

def outcome: (answer: Result Socket Net.Error) → Text
  | Ok _ => "connected"
  | Err error => name error

-- Connects to our own listener at `host`, and talks both ways.
def converse (listener: Listener) (host: Text) (port: Nat): {Net, IO} () :=
  match Net.connect ({ host, port }, limit) with
    | Err error => IO.print "${host}: ${name error}"
    | Ok ours =>
      match Net.accept listener with
        | Err error => IO.print "${host}: accept: ${name error}"
        | Ok theirs =>
          let _ := Net.send (ours, ["ping".utf8], limit)
          let there := heard (Net.receive (theirs, limit))
          let _ := Net.send (theirs, ["pong".utf8], limit)
          let back := heard (Net.receive (ours, limit))
          Net.close ours
          let after := heard (Net.receive (theirs, limit))
          Net.close theirs
          let stale := heard (Net.receive (ours, limit))
          IO.print "${host}: connected; heard ${there}, then ${back}, then ${after}; once closed, ${stale}"

def session (): {Net, IO} () := match Net.listen (Loopback, 0) with
  | Err error => IO.print "listen: ${name error}"
  | Ok listening =>
    let port := listening.port
    converse listening.listener "127.0.0.1" port
    converse listening.listener "localhost" port
    IO.print "no time: ${outcome (Net.connect ({ host = "127.0.0.1", port }, Duration.ofSeconds 0))}"
    let hurried :=
      (List.replicate 40 ()).map (_ => outcome (Net.connect ({ host = "localhost", port }, Duration.ofSeconds 0)))
    IO.print "no time, by name, forty times: ${(hurried.filter (said => said == "TimedOut")).length} TimedOut"
    converse listening.listener "localhost" port
    Net.stopListening listening.listener
    IO.print "nobody listening: ${outcome (Net.connect ({ host = "127.0.0.1", port }, limit))}"
    IO.print "no such name: ${outcome (Net.connect ({ host = "nowhere.invalid", port = 80 }, limit))}"
    IO.print "not a port: ${outcome (Net.connect ({ host = "127.0.0.1", port = 65536 }, limit))}"
    IO.print "the wrong shape: ${name (Net.errorOf (IO.host ("net.connect", Host.Wire.Absent)))}"

def main(): {IO} () := Net.real session
