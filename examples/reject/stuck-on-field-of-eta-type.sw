-- expect-error: E-REFL
-- `Bag` has eta, so `Bag.isEmpty b` waits for the field `b.items`, not for
-- `b`: the note names the field, and doesn't suggest a `match` on `b`, which
-- would change nothing.
import Std (Nat, Bool)

type Bag = { items: List Nat }

def Bag.isEmpty (b: Bag): Bool := match b.items with
  | [] => True
  | [_, .._] => False

theorem emptyBag ∀ (b: Bag) (none: b.items = []): b.isEmpty = True := byComputing
