-- expect-error: E-TYPE-MISMATCH
-- `run` and `() => run ()` give the same for `()`, but aren't equal by
-- computing: `()` has no eta (docs/core.md, "Record eta"). The message shows
-- both as they are and names the theorem that they are equal, where nothing
-- else differs: the last two have no such note.
import Std (Nat, Throw)

theorem thunk ∀ (holds: (() → {Throw Text} Nat) → Prop) (run: () → {Throw Text} Nat) (given: holds run):
    holds (() => run ()) :=
  given

theorem run ∀ (holds: (() → {Throw Text} Nat) → Prop) (run: () → {Throw Text} Nat) (given: holds (() => run ())):
    holds run :=
  given

theorem ofCall ∀ (holds: (() → Nat) → Prop) (make: Nat → () → Nat) (given: holds (make 1)): holds (() => make 1 ()) :=
  given

theorem equal ∀ (run: () → {Throw Text} Nat): (() => run ()) = run := byComputing

theorem another ∀ (holds: (() → Nat) → Nat → Prop) (run: () → Nat) (given: holds run 1): holds (() => run ()) 2 := given

theorem inside ∀ (holds: (Nat → () → Nat) → Prop) (make: Nat → () → Nat) (given: holds make):
    holds (n => () => make n ()) :=
  given
