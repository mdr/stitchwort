-- expect-error: E-TYPE-MISMATCH
-- A law for programs of `{Store, Timer}`, used for one of `{Store}` where
-- `{Store, Timer, Door}` is wanted: the program is moved twice on one side and
-- once on the other. That isn't printed, and the two types also print apart in
-- `rule` against `n => rule n`, which is one function. The message shows one
-- form of it, and says what the program is written for and moved to (SW-8770).
-- `named`, whose program names the whole row, checks.
import Std (Nat)

ability Store where
  put: Nat → {Store} ()

ability Timer where
  tick: () → {Timer} Nat

ability Door where
  shut: () → {Door} ()

theorem moved ∀ (keeps: (Nat → Prop) → (() → {Store, Timer, Door} Nat) → Prop) (rule: Nat → Prop)
    (program: () → {Store} Nat)
    (law: ∀ [rule: Nat → Prop] (timed: () → {Store, Timer} Nat) => keeps (n => rule n) (() => timed ())):
    keeps rule (() => program ()) :=
  law (() => program ())

theorem named ∀ (keeps: (Nat → Prop) → (() → {Store, Timer, Door} Nat) → Prop) (rule: Nat → Prop)
    (program: () → {Store, Timer, Door} Nat)
    (law: ∀ [rule: Nat → Prop] (whole: () → {Store, Timer, Door} Nat) => keeps (n => rule n) (() => whole ())):
    keeps rule (() => program ()) :=
  law (() => program ())

-- Inside a call that is moved too, it is the program inside that the note is
-- about.
theorem inside ∀ (keeps: (() → {Store, Timer, Door} Nat) → Prop) (run: (() → {Store, Timer, Door} Nat) → {Store} Nat)
    (program: () → {Store} Nat)
    (law: ∀ (timed: () → {Store, Timer} Nat) => (let ran: () → {Store, Timer} Nat := () => run (() => timed ());
                                                 keeps (() => ran ()))):
    keeps (() => run (() => program ())) :=
  law (() => program ())
