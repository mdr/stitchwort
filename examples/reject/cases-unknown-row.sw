-- expect-error: E-CASES-BUDGET
-- Inside a larger proof nothing says yet which row `Effect.passes` is about,
-- and `cases` splits on the operations of every row it could be until its
-- steps are used up. The error says so, and `answeredSame` is what it advises
-- (SW-8562).
import Std (Effect, Eq, Fail, Nat, Throw)

ability Ask where
  ask: Nat → {Ask} Nat

ability Store (s: Type) where
  read: () → {Store s} s

def answered (service: () → {Throw r, Fail, Ask, Store s} a) (): {Throw r, Fail, Store s} a :=
  handle service() with
    | return x => x
    | Ask.ask n, resume => resume n

theorem answeredSame ∀ (service: () → {Throw r, Fail, Store s} a): answered (() => service ()) () = service () :=
  Effect.passes answered cases

theorem inPlace ∀ (service: () → {Throw r, Fail, Store s} a)
    (rule: (() → {Throw r, Fail, Store s} a) → Prop) (holds: rule service):
    rule (() => answered (() => service ()) ()) :=
  rewrite Effect.passes answered cases then holds
