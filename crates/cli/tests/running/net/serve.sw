-- The program `tests/running/net.rs` calls: a server on 127.0.0.1 at a port
-- the system picks, which prints the port, then a line for each caller
-- saying how it went. Its argument chooses: `scripted` plays the friendly
-- session against `Net.scripted`, `checks` asks for what must be refused,
-- `hostile` serves up to 20 callers, and anything else serves 3.
import Std (Bytes, Duration, Host, IO, Listener, Net, Socket)
import Std.Net.Interface (Loopback)
import Std.Net.Received (Arrived, Closed, TimedOut)
import Std.Net.Step (HangsUp, Resets, Says, Waits)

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

-- Every wait's limit: long enough that a busy machine doesn't time out a
-- caller who is answering, short enough that the silent ones cost a test
-- little.
def limit: Duration := Duration.ofMillis 1500

-- Sends `piece` again and again to a caller, until a send fails.
def pour (socket: Socket) (piece: Bytes): (turns: Nat) → {Net} Text
  | 0 => "poured it all"
  | Succ turns =>
    match Net.send (socket, [piece, piece], limit) with
      | Ok _ => pour socket piece turns
      | Err error => "send: ${name error}"

-- Receives to the caller's end, after `Net.finishSending`.
def drain (socket: Socket) (unread: Nat): (turns: Nat) → {Net} Text
  | 0 => "still coming"
  | Succ turns =>
    match Net.receive (socket, limit) with
      | Ok (Arrived bytes) => drain socket (unread + bytes.length) turns
      | Ok Closed => "finished, and read ${unread} more bytes to the end"
      | Ok TimedOut => "timed out reading to the end"
      | Err error => "receive: ${name error}"

-- One caller. The first byte of a piece chooses: `P` pours, `F` answers
-- and finishes, `Q` leaves everything open, anything else is echoed.
def talk (socket: Socket) (heard: Nat): (turns: Nat) → {Net} Text
  | 0 => "too many turns"
  | Succ turns =>
    match Net.receive (socket, limit) with
      | Ok (Arrived bytes) =>
        let first := match bytes.get 0 with
          | Some byte => byte.value
          | None => 0
        if first == 80 then pour socket bytes 100000
        else if first == 81 then "quit"
        else
          match Net.send (socket, [bytes], limit) with
            | Err error => "send: ${name error}"
            | Ok _ =>
              if first == 70 then
                Net.finishSending socket
                drain socket 0 1000
              else talk socket (heard + bytes.length) turns
      | Ok Closed => "closed after ${heard} bytes"
      | Ok TimedOut => "timed out after ${heard} bytes"
      | Err error => "receive: ${name error} after ${heard} bytes"

def serve (listener: Listener): (callers: Nat) → {Net, IO} ()
  | 0 => Net.stopListening listener
  | Succ callers =>
    match Net.accept listener with
      | Err error => IO.print "accept: ${name error}"
      | Ok socket =>
        let outcome := talk socket 0 100
        if outcome == "quit" then IO.print "leaving a caller and the listener open"
        else
          Net.close socket
          let after := match Net.send (socket, [], limit) with
            | Err error => name error
            | Ok _ => "sent"
          IO.print "${outcome}; then ${after}"
          serve listener callers

def received: (answer: Result Net.Received Net.Error) → Text
  | Err error => name error
  | Ok _ => "an answer"

def listened: (answer: Result Net.Listening Net.Error) → Text
  | Err error => name error
  | Ok _ => "listening"

def checks (): {Net, IO} () := match Net.listen (Loopback, 0) with
  | Err error => IO.print "listen: ${name error}"
  | Ok first =>
    IO.print "a listener as a socket: ${received (Net.receive (Socket.fromNumber first.listener.toNumber, limit))}"
    IO.print "made up, 0: ${received (Net.receive (Socket.fromNumber 0, limit))}"
    IO.print "made up, 1024: ${received (Net.receive (Socket.fromNumber 1024, limit))}"
    IO.print "made up, 1025: ${received (Net.receive (Socket.fromNumber 1025, limit))}"
    IO.print "the same port again: ${listened (Net.listen (Loopback, first.port))}"
    Net.stopListening first.listener
    let stopped := match Net.accept first.listener with
      | Err error => name error
      | Ok _ => "a caller"
    IO.print "a listener that has stopped: ${stopped}"
    IO.print "the port once it is given back: ${listened (Net.listen (Loopback, first.port))}"
    IO.print "the wrong shape: ${name (Net.errorOf (IO.host ("net.listen", Host.Wire.Absent)))}"
    IO.print "the wrong shape: ${name (Net.errorOf (IO.host ("net.send", Host.Wire.Items [Host.Wire.Words "1"])))}"
    match Net.listen (Loopback, 0) with
      | Err error => IO.print "listen: ${name error}"
      | Ok second =>
        Net.close (Socket.fromNumber second.listener.toNumber)
        IO.print "a listener closed as a socket: ${listened (Net.listen (Loopback, second.port))}"

def real (callers: Nat) (): {Net, IO} () := match Net.listen (Loopback, 0) with
  | Err error => IO.print "listen: ${name error}"
  | Ok listening =>
    IO.print "port ${listening.port}"
    serve listening.listener callers

def main(): {IO} () := match IO.args() with
  | ["scripted"] =>
    let _ :=
      Net.scripted
        [
          [Says "hello".utf8, Says " there".utf8, HangsUp],
          [Says "x".utf8],
          [Says "a".utf8, Waits (Duration.ofMillis 300), Resets]
        ]
        (() =>
          IO.print "port 0"
          serve (Listener.fromNumber 0) 3)
    ()
  | ["checks"] => Net.real checks
  | ["hostile"] => Net.real (real 20)
  | _ => Net.real (real 3)
