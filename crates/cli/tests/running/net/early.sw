-- The program `tests/running/net.rs` runs for `Http.Client.overNet`: it
-- posts a body far longer than the sockets' buffers hold to the server on
-- 127.0.0.1 at the port it is given, and says what came of it and whether
-- that took as long as the call's limit. It reaches nothing but this
-- machine.
import Std (Clock, Duration, Http, IO, Net, Text)
import Std.Http (Client, Origin)
import Std.Http.Unanswered (NoAnswer)

def post (to: Origin) (): {Client, Clock, IO} () :=
  let answer :=
    match Client.send {
      to,
      request = Http.Test.postText "/items" ("0123456789abcdef".repeat (16 * 65536)),
      within = Duration.ofSeconds 20
    } with
      | Ok response => "${response.status.code} ${response.body.toTextLossy}"
      | Err (NoAnswer why) => "no answer: ${why}"
      | Err _ => "another error"
  IO.print answer
  IO.print (if (Clock.elapsed ()).toMillis < 15000 then "in time" else "at the limit")

def main (): {IO} () := match (IO.args ()).last.flatMap (port => Origin.parse "http://127.0.0.1:${port}") with
  | Some to => Net.real (() => Clock.real (() => Client.overNet (post to)))
  | None => IO.print "which port?"
