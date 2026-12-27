-- expect-error: E-UNKNOWN-FIELD
-- `impossible` is for a proof of `Void`. An equation that can't hold isn't one,
-- and the note says how to use it. (SW-8749)
import Std (List, Nat)

theorem fromClash ∀ (n: Nat) (clash: [n] = []): n = 0 := clash.impossible
