-- expect-error: E-UNIVERSE
-- `Void.absurd` gives a value of a type of data: its result type is a
-- `Type`, which a proposition isn't. The note names `Void.impossible`, the
-- same eliminator for propositions (`x.impossible`).

import Std (Void)

theorem never ∀ (x: Void): 1 = 2 := Void.absurd x
