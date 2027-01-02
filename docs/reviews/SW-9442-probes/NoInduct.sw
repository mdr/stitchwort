--| `sink` calls itself, but its measure isn't shown to fall. The second
--| message says that it doesn't call itself.
import Std (Nat)

def sink (n: Nat): Nat
    decreasing n
:=
  if n == 0 then 0 else sink (n - 0)

theorem sinkZero ∀ (n: Nat): sink n = 0 := match induct (sink n) with ?
