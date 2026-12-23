-- Chapter 8: an echo server, on the real network in `main` and against scripted callers in a test.
import Std (Bytes, Duration, IO, Listener, Net, Socket)
import Std.Net.Received (Arrived)
import Std.Net.Step (HangsUp, Says)

-- Sends back what arrives, for at most `turns` pieces, then hangs up.
def echo (socket: Socket): (turns: Nat) → {Net} ()
  | 0 => Net.close socket
  | Succ turns =>
    match Net.receive (socket, Duration.ofSeconds 5) with
      | Ok (Arrived bytes) =>
        match Net.send (socket, [bytes], Duration.ofSeconds 5) with
          | Ok _ => echo socket turns
          | Err _ => Net.close socket
      | _ => Net.close socket

-- One caller at a time, for `callers` of them, or until `accept` fails.
def serve (listener: Listener): (callers: Nat) → {Net} ()
  | 0 => Net.stopListening listener
  | Succ callers =>
    match Net.accept listener with
      | Ok socket =>
        echo socket 100
        serve listener callers
      | Err _ => Net.stopListening listener

test "each caller hears what it said, and is hung up on" :=
  let callers :=
    (Net.scripted [[Says "hello".utf8, Says " there".utf8, HangsUp], [Says "quiet after this".utf8]] (() =>
      serve (Listener.fromNumber 0) 5)).snd
  callers.map (.heard) == ["hello there", "quiet after this"] && callers.all (caller => !caller.open)

def main(): {IO} () := Net.real (() =>
  match Net.listen (Net.Interface.Loopback, 0) with
    | Ok listening =>
      IO.print "listening on ${listening.port}"
      serve listening.listener 3
    | Err _ => IO.print "can't listen")
