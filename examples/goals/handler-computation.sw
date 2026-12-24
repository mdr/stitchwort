-- A computation in a goal or a hypothesis reads as the program written, not
-- as what the compiler made of it: a thunk `() => …` is `_ => …` (the term
-- doesn't say which pattern ignored the argument), a call of a function
-- with a narrower row is the call, and a handler that has started on a
-- computation is `(handle … with …)` with a note. No `liftD`, `translate`,
-- `Ops`, `Plus`, `sigInject` or `arg`. (An operation that has been reached,
-- `let y := Parse.mark (); …`, is in the `partial-unfold` examples.)
import Std (Fail, Nat, Option, Result, State, Text)

ability Clock where
  minute: () → {Clock} Nat

def Clock.fixed (now: Nat) (prog: () → {Clock | e} a): {e} a :=
  handle prog() with
    | return result => result
    | Clock.minute (), resume => resume now

def half (n: Nat): {Fail} Nat := if n % 2 == 0 then n / 2 else Fail.fail "odd"

def later (start: Nat): {Clock, Fail} Nat := if start < Clock.minute () then Fail.fail "already started" else half start

-- The statement's own thunk, and a call into a narrower row.
theorem halfDoubles ∀ (n k: Nat) (halved: Fail.toResult (() => half n) = Ok k): k + k = n := ?

-- Two handlers, the inner computation in a row of two abilities.
theorem laterIsHalf ∀ (start now k: Nat)
    (answered: Fail.toResult (() => Clock.fixed now (() => later start)) = Ok k):
    k + k = start :=
  ?

-- After a `match` has computed the hypothesis: both handlers have started,
-- the clock's has answered `Clock.minute ()`, and what is left to run shows.
theorem laterEven ∀ (start now k: Nat)
    (answered: Fail.toResult (() => Clock.fixed now (() => later start)) = Ok k):
    k + k = start :=
  match even: start % 2 == 0 with
    | True => ?
    | False => ?

-- A handler that has started: its clauses aren't shown.
theorem counted ∀ (start: Nat): (State.run start (() => State.modify (c => c + 1))).fst = start + 1 := ?
