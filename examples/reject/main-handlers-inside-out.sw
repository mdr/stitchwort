-- expect-error: E-ABILITY
-- `Client.overNet` performs `Net` and `Clock` itself, so their handlers go
-- outside it.
import Std (Clock, Net, Result, Text)
import Std.Http (Client, Origin, Path, Problem)
import Std.Http.Method (Get)

def up (): {Client} Result Text Problem :=
  Client.call Get (Origin.of "http://127.0.0.1:8931") (Path.from "up" |> .path) () Text

def main(): {IO} () := Client.overNet (() => Net.real (() => Clock.real (() => IO.print "${up ()}")))
