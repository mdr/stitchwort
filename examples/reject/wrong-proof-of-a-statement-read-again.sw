-- expect-error: E-TYPE-MISMATCH
-- `its` is about `count n` and the statement about `count (n + 1)`. The proof fails
-- against the statement as it is read first, and against the statement read with
-- its rows known: the first error is told, once.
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
    Kept (() => Clock.fixed now (() => (item (() => count (n + 1))).run ())) :=
  law (item (() => count (n + 1))) (answer => Kept (() => Clock.fixed now (() => answer ()))) (handles its)
