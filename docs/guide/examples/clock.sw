-- Chapter 8: the clock and the environment, real in `main` and fixed in a test.
import Std (Clock, Env, IO, Instant)

def greeting (): {Clock, Env} Text :=
  "Hello, ${Env.getOr "USER" "stranger"}, ${(Clock.now ()).toSeconds} seconds into 1970"

test "greets by name, at a known time" :=
  Clock.fixed (Instant.ofSeconds 90) (() => Env.fixed [("USER", "Ada")] greeting) == "Hello, Ada, 90 seconds into 1970"

def main(): {IO} () := Clock.real (() => Env.real (() => IO.print (greeting ())))
