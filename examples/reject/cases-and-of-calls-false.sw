-- expect-error: E-CASES
-- The number that the record keeps is `n`, not the next one.
import Std (Bool, Nat, Option)

def isSmall (n: Nat): Bool := n < 10

def isOdd (n: Nat): Bool := n % 2 == 1

type Small = { value: Nat, ok: isSmall value = True }

def Small.ofNat (n: Nat): Option Small := if h: isSmall n && isOdd n then Some { value = n, ok = h.left } else None

theorem Small.ofNatNext ∀ (n: Nat) (s: Small) (found: Small.ofNat n = Some s): s.value = n + 1 := cases
