-- Chapter 12: the shortest whole service.
-- begin whole
import Std (Fail, Http, IO)
import Std.Http (Hole, Path, Route)
import Std.Http.Method (Get)

def routes: Http.Routes e :=
  [Route.on Get (Path.from "hello" |> .hole (Hole.text "name")) (name => Http.ok "hello, ${name}")]

def main(): {IO, Fail, Partial} () := Http.serve routes

test "a greeting" := routes.answer (Http.Test.get "/hello/ada") == Http.ok "hello, ada"
-- end whole
