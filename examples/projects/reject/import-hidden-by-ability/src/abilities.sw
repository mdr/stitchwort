namespace Routing.Abilities

import Std (Nat)
import Routing.Base (three)

ability Routing where
  asked: () → {Routing} Nat

def four: Nat := three + 1
