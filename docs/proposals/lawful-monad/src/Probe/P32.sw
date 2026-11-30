namespace Probe.P32

import Std (List)

--| Can a dictionary field be effect-polymorphic, as `List.flatMap` is?
type Bind (f: Type → Type): Type 1 = {
  flatMap: [a b: Type] → f a → (a → {e} f b) → {e} f b
}

def listBind: Bind (a => List a) := { flatMap = List.flatMap }
