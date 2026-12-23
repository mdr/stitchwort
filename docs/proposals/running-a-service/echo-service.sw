-- A stand-in for a service, for ../running-a-service.md: it answers each line
-- of standard input with a line on standard output, as a service answers
-- requests, and says when it starts and when its input ends. Used to see what
-- signals, pipes and start-up do to a built program today.
namespace Probe

import Std (IO, Nat, Option)

--| Answers lines until the input ends; `served` counts them.
def serve (served: Nat): {IO, Partial} Nat := match IO.readLine () with
  | None => served
  | Some line =>
    IO.print "answer ${served}: ${line}"
    serve (served + 1)

def main(): {IO, Partial} () :=
  IO.print "ready"
  let served := serve 0
  IO.print "input ended after ${served} requests"
