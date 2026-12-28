-- expect-error: E-MUTUAL-KIND
-- `crate.size` really is `Crate.size`: the constructor uses the definition,
-- which matches on the type. The message doesn't say the cycle may be
-- artificial, since types have settled what the dot call means (SW-8987).
import Std (List)

type Crate =
  | Empty
  | Holds (inner: List Crate) (small: List.All (crate => crate.size ≤ 10) inner)

def Crate.size: Crate → Nat
  | Empty => 0
  | Holds inner _ => inner.length
