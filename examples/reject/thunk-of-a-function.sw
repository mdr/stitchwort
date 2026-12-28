-- expect-error: E-TYPE-MISMATCH
-- `run` and `() => run ()` give the same for `()`, but aren't equal by
-- computing: `()` has no eta (docs/core.md, "Record eta"). The message shows
-- both as they are.
import Std (Throw)

theorem thunk ∀ (holds: (() → {Throw Text} Nat) → Prop) (run: () → {Throw Text} Nat) (given: holds run):
    holds (() => run ()) :=
  given
