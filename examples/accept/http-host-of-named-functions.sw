-- `Http.Serve.Host` built from named functions, two abilities among them
-- (SW-7737).
import Std (Clock, Emit, Fail, Http, IO, List, Net, Throw)
import Std.Net.Step (Says)

def respond (request: Http.Request): {Throw Http.ApiError, Fail} Http.Response := Http.ok "hello"

def serve (): {Net, Clock, Emit Text, Fail, Partial} () :=
  Http.serveOver
    { now = Clock.now, elapsed = Clock.elapsed, pause = Clock.pause, say = Emit.emit }
    Net.Interface.Loopback
    8080
    {}
    (request => Http.outcome respond request)

def main (): {IO, Partial} () :=
  let ran := Http.Test.scripted [[Says "GET / HTTP/1.1\r\nHost: a\r\n\r\n".utf8]] serve
  IO.print "${ran.statuses} ${ran.lines}"
