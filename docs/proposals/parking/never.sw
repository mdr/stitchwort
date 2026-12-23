-- Requests that might not finish (docs/proposals/parking-experiment.md §5).
-- A handler may go around `Partial` code, so such a request can be run to its
-- end with every answer given at once. It can't be parked: the two files in
-- refused/ are the attempts.
namespace Never

import Std (Nat, Text)

ability Host where
  quote: Nat → {Host} Nat

-- Asks for quotes until one is at least `enough` pence: a loop with no bound.
def haggle (grams enough: Nat): {Host, Partial} Nat :=
  let pence := Host.quote grams
  if enough ≤ pence then pence else haggle (grams + 1) enough

--| Runs a request with each quote answered at once, a penny a gram.
def alone (request: () → {Host, Partial} a): {Partial} a :=
  handle request() with
    | return result => result
    | Host.quote grams, resume => resume grams

--| Answers the first quote and nothing after it: the rest of the request,
--| loop and all, is never run.
def firstQuoteOnly (request: () → {Host, Partial} Nat): {Partial} Text :=
  handle request() with
    | return result => "finished with ${result}"
    | Host.quote grams, _ => "dropped at its first quote, for ${grams} g"

test "a request that might not finish, run alone" := alone (() => haggle (grams := 1) (enough := 40)) == 40

test "dropped at an operation, a loop that would never end costs nothing" :=
  firstQuoteOnly (() => haggle (grams := 1) (enough := 0) + haggle (grams := 1) (enough := 1000000000000))
    == "dropped at its first quote, for 1 g"
