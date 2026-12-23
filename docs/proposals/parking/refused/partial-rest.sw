-- expect-error: E-POSITIVITY
-- A parked request whose rest might not finish can't be a field of the queue's type.
namespace PartialRest

import Std (List, Nat)

ability Host where
  quote: Nat → {Host} Nat

type Parked (a: Type): Type =
  | Done (result: a)
  | AtQuote (grams: Nat) (rest: Nat → {Partial} Parked a)
