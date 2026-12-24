-- expect-error: E-UNIVERSE
-- `Empty.absurd` gives a value of a type of data: its result type is a
-- `Type`, which a proposition isn't. The note names `Empty.impossible`, the
-- same eliminator for propositions (accept/empty-impossible-proposition.sw).

import Std (Empty)

theorem neverReturned ∀ (stopped: Empty): 1 = 2 := Empty.absurd stopped
