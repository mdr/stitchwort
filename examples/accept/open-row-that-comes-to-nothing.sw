-- `item`'s row in the statement is worked out from `count`, which performs `Clock`
-- and `State Nat`, and that these are all is known only later. A program moved out
-- of the row before that is another term than one moved out of the row it comes to,
-- which is what `its` and the proof have, so a statement that made such a move is
-- read again with its rows known.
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

theorem written ∀ (now: Instant) (n: Nat)
    (its: Kept (() => Clock.fixed now (() => count n))):
    Kept (() => Clock.fixed now (() => (item (() => count n)).run ())) :=
  law (item (() => count n)) (answer => Kept (() => Clock.fixed now (() => answer ()))) (handles its)

theorem blank ∀ (now: Instant) (n: Nat)
    (its: Kept (() => Clock.fixed now (() => count n))):
    Kept (() => Clock.fixed now (() => (item (() => count n)).run ())) :=
  law _ (answer => Kept (() => Clock.fixed now (() => answer ()))) (handles its)
