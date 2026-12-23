-- expect-error: E-PARTIAL
-- A request that might not finish can't be kept as a pure function, even by a partial scheduler.
namespace PartialRequest

import Std (List, Nat)

ability Host where
  quote: Nat → {Host} Nat

type Parked (a: Type): Type =
  | Done (result: a)
  | AtQuote (grams: Nat) (rest: Nat → Parked a)

def start (request: () → {Host, Partial} a): {Partial} Parked a :=
  handle request() with
    | return result => Done result
    | Host.quote grams, resume => AtQuote grams (answer => resume answer)
