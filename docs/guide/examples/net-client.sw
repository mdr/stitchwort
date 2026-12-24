-- Chapter 8: a client that connects, asks and hears the answer, on the real network in `main` and against a scripted peer in a test.
import Std (Bytes, Duration, IO, Net, Socket)
import Std.Net.Received (Arrived)

def limit: Duration := Duration.ofSeconds 5

-- Receives until a whole line has come, for at most `turns` pieces.
def line (socket: Socket) (sofar: Bytes): (turns: Nat) → {Net} Option Text
  | 0 => None
  | Succ turns =>
    match Net.receive (socket, limit) with
      | Ok (Arrived bytes) =>
        let all := sofar.append bytes
        match all.toTextLossy.stripSuffix "\n" with
          | Some whole => Some whole
          | None => line socket all turns
      | _ => None

-- Asks the time service on this machine for the time.
def ask (): {Net} Result (Option Text) Net.Error := match Net.connect ({ host = "localhost", port = 3700 }, limit) with
  | Err error => Err error
  | Ok socket =>
    let _ := Net.send (socket, ["TIME\n".utf8], limit)
    let answer := line socket Bytes.empty 10
    Net.close socket
    Ok answer

test "asks, and hears the answer however it is cut" :=
  Net.expecting [[{ hears = "TIME\n".utf8, does = Net.Step.inPieces 3 "12:30\n".utf8 }]] ask == (Ok (Some "12:30"), [])
test "a service that is down is an error to handle" := (Net.scripted [] ask).fst == Err Net.Error.Refused

def main(): {IO} () := Net.real (() =>
  match ask () with
    | Ok (Some time) => IO.print time
    | Ok None => IO.print "no answer"
    | Err Net.Error.NoSuchName => IO.print "no such machine"
    | Err Net.Error.Refused => IO.print "the service is down"
    | Err Net.Error.TimedOut => IO.print "no connection in five seconds"
    | Err _ => IO.print "can't connect")
