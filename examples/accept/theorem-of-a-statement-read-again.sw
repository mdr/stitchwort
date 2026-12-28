-- The proof of `stated` checks only against its statement read with the rows of
-- the call of `item` known from the start. What comes after it has the theorem
-- at that statement: a theorem that is stated the same way, and one that has it
-- as a part.
import Std (Clock, Effect, Fail, Instant, Nat, State, Throw)

type Item (e: Effect.Effects) = { run: () → {Throw Nat, Fail | e} Nat }

def item (run: () → {Throw Nat, Fail | e} Nat): Item e := { run }

type Handles (e: Effect.Effects) (item: Item e) (holds: (() → {Throw Nat, Fail | e} Nat) → Prop): Prop =
  | Given (answers: holds (() => item.run ()))

theorem handles ∀ [e: Effect.Effects] [run: () → {Throw Nat, Fail | e} Nat]
    [holds: (() → {Throw Nat, Fail | e} Nat) → Prop] (answers: holds (() => run ())):
    Handles e (item run) holds :=
  Handles.Given answers

theorem law ∀ (item: Item e) (holds: (() → {Throw Nat, Fail | e} Nat) → Prop)
    (each: Handles e item holds):
    holds (() => item.run ()) :=
  match each with | Handles.Given answers => answers

def count (n: Nat): {Throw Nat, Fail, Clock, State Nat} Nat := match n with
  | 0 => State.get ()
  | Succ n => count n + 1

type Kept (prog: () → {Throw Nat, Fail, State Nat} Nat): Prop = | Is

theorem stated ∀ (now: Instant) (n: Nat)
    (its: Kept (() => Clock.fixed now (() => count n))):
    Kept (() => Clock.fixed now (() => (item (() => count n)).run ())) :=
  law (item (() => count n)) (answer => Kept (() => Clock.fixed now (() => answer ()))) (handles its)

theorem used ∀ (now: Instant) (n: Nat)
    (its: Kept (() => Clock.fixed now (() => count n))):
    Kept (() => Clock.fixed now (() => (item (() => count n)).run ())) :=
  stated now n its

theorem beside ∀ (now: Instant) (n: Nat)
    (its: Kept (() => Clock.fixed now (() => count n))):
    n = n ∧ Kept (() => Clock.fixed now (() => (item (() => count n)).run ())) :=
  (byComputing, stated now n its)
