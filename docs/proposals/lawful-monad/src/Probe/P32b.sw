namespace Probe.P32b

import Std (List, Option)
import Std.Effect (Effects)

--| A dictionary field that is effect-polymorphic, as `List.flatMap` is, with
--| the row bound explicitly.
type Bind (f: Type → Type): Type 1 = {
  flatMap: [a b: Type] → [e: Effects] → f a → (a → {e} f b) → {e} f b
}

def listBind: Bind (a => List a) := { flatMap = List.flatMap }

def optionBind: Bind (a => Option a) := { flatMap = Option.flatMap }
