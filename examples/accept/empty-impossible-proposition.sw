-- From a value of `Empty`, a proposition follows by `impossible`, by dot
-- notation or by name; `Empty.absurd` is for a type of data
-- (reject/empty-absurd-proposition.sw).

import Std (Empty)

theorem neverReturned ∀ (stopped: Empty): 1 = 2 := stopped.impossible

theorem neverReturnedByName ∀ (stopped: Empty): 1 = 2 := Empty.impossible stopped

def anyNumber (stopped: Empty): Nat := Empty.absurd stopped
