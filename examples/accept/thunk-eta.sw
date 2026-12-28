-- A fact about `run` proves the same of `() => run ()`, and the other way, by
-- `Function.thunkEta` (SW-8994).
import Std (Function, Nat, Throw)

theorem there ∀ (holds: (() → {Throw Text | e} Nat) → Prop) (run: () → {Throw Text | e} Nat) (given: holds run):
    holds (() => run ()) :=
  rewrite Function.thunkEta run then given

theorem back ∀ (holds: (() → {Throw Text} Nat) → Prop) (run: () → {Throw Text} Nat) (given: holds (() => run ())):
    holds run :=
  rewrite <- Function.thunkEta run then given

theorem pure ∀ (holds: (() → Nat) → Prop) (run: () → Nat) (given: holds run): holds (() => run ()) :=
  rewrite Function.thunkEta run then given
