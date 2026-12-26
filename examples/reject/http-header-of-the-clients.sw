-- expect-error: E-AUTO-FALSE
-- A call can't set a header that the client writes itself, or write a secret out as text.
import Std (Http, Text)
import Std.Http (Client, Origin, Path, Problem)
import Std.Http.Method (Get)

def note (): {Client} Text :=
  let answer :=
    Client.call Get
      (Origin.of "http://notes")
      (Path.from "notes").path
      ()
      Text
      (headers := [("host", "elsewhere"), ("x-api-key", "k")])
  answer.toOption.getOr ""
