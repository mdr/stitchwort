-- Two handlers that have started on the same computation are shown alike,
-- `(handle … with …)`, since the clauses aren't shown. Where the clauses differ,
-- a note says whose they are and where (SW-7937); where they don't, none does.
import Std (Fail, Nat, Option, Result, Text)

ability Clock where
  minute: () → {Clock} Nat

def Clock.fixed (now: Nat) (prog: () → {Clock | e} a): {e} a :=
  handle prog() with
    | return result => result
    | Clock.minute (), resume => resume now

def Clock.late (now: Nat) (prog: () → {Clock | e} a): {e} a :=
  handle prog() with
    | return result => result
    | Clock.minute (), resume => resume (now + 1)

def half (n: Nat): {Fail} Nat := if n % 2 == 0 then n / 2 else Fail.fail "odd"

def work (start: Nat) (rest: () → {Clock, Fail} Nat): {Clock, Fail} Nat :=
  let first := half start
  first + rest ()

-- In a hypothesis and the goal.
theorem apart ∀ (start k: Nat) (rest: () → {Clock, Fail} Nat)
    (answered: Fail.toResult (() => Clock.fixed 3 (() => work start rest)) = Ok k):
    Fail.toResult (() => Clock.late 3 (() => work start rest)) = Ok k :=
  match even: start % 2 == 0 with | True => ?

-- On the two sides of the goal.
theorem inGoal ∀ (start: Nat) (rest: () → {Clock, Fail} Nat):
    Fail.toResult (() => Clock.fixed 3 (() => work start rest))
      = Fail.toResult (() => Clock.late 3 (() => work start rest)) :=
  match even: start % 2 == 0 with
    | True => ?
    | False => byComputing

-- The same handler twice: nothing to say.
theorem alike ∀ (start k: Nat) (rest: () → {Clock, Fail} Nat)
    (answered: Fail.toResult (() => Clock.fixed 3 (() => work start rest)) = Ok k):
    Fail.toResult (() => Clock.fixed 3 (() => work start rest)) = Ok k :=
  match even: start % 2 == 0 with | True => ?
