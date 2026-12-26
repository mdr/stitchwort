-- expect-error: E-ABILITY
-- `main` can't have `Client` in its type, so the message names what handles
-- it, and what goes outside that.
import Std (Clock, Net, Result, Text)
import Std.Http (Client, Origin, Path, Problem)
import Std.Http.Method (Get)

def up (): {Client} Result Text Problem :=
  Client.call Get (Origin.of "http://127.0.0.1:8931") (Path.from "up" |> .path) () Text

def main(): {IO} () := IO.print "${up ()}"
