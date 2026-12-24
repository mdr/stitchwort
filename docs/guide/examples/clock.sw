-- Chapter 8: the clock and the environment, real in `main` and fixed in a test.
import Std (Clock, Date, Env, IO, Instant)

def greeting (): {Clock, Env} Text := "Hello, ${Env.getOr "USER" "stranger"}, it is ${Clock.now ()}"

test "greets by name, at a known time" :=
  let teatime := Instant.at (Date.of 2026 12 24) 16 0 0
  Clock.fixed teatime (() => Env.fixed [("USER", "Ada")] greeting) == "Hello, Ada, it is 2026-12-24T16:00:00Z"

def main(): {IO} () := Clock.real (() => Env.real (() => IO.print (greeting ())))
