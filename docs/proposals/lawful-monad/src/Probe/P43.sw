namespace Probe.P43

import Std (List)

type Bind (f: Type → Type): Type 1 = {
  flatMap: [a b: Type] → f a → (a → f b) → f b
}

--| An effect-polymorphic library function as a pure field, with no lambda
--| around it (what known-instance projection needs: the field is a definition).
def listBind: Bind (a => List a) := { flatMap = List.flatMap }

theorem shown ∀ (xs: List Nat): listBind.flatMap xs (x => [x]) = xs := ?
