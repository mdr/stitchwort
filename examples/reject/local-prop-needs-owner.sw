-- expect-error: E-TYPE-MISMATCH
-- `byComputing` at a local proposition that calls the theorem it is in, so
-- that it doesn't compute yet: the message names it and says why.
import Std (Nat)

theorem same ∀ (n: Nat): n = n := match n with
  | 0 => byComputing
  | Succ n =>
    def Goal (m: Nat): Prop := same n = same n
    let done: Goal 3 := byComputing
    byComputing
