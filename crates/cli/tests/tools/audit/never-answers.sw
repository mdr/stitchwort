-- What `stitchwort audit` says of "every result of `f x` is good" (SW-9028): the
-- test is `a_spec_of_a_computation_that_gives_no_result_warns`.

import Std (Nat, Text, List, Fail, Effect, Empty, IO, Void)

-- Warned of: it fails whatever its argument.
def never (text: Text): {Fail} Nat := Fail.fail "not yet"

theorem neverSpec ∀ (text: Text): Effect.Always (x => x < 0) (never text) := y => match y with | ()

-- Warned of, though the statement doesn't compute without knowing `n`.
def either (n: Nat): {Fail} Nat := match n with
  | 0 => Fail.fail "none"
  | _ => Fail.fail "some"

theorem eitherSpec ∀ (n: Nat): Effect.Always (x => x < 0) (either n) := match n with
  | 0 => y => Empty.impossible y
  | Succ m => y => Empty.impossible y

-- Not warned of: it answers on 0.
def small (n: Nat): {Fail} Nat := match n with
  | 0 => 0
  | _ => Fail.fail "large"

theorem smallSpec ∀ (n: Nat): Effect.Always (x => x < 9) (small n) := match n with
  | 0 => byComputing
  | Succ m => y => Empty.impossible y

-- Warned of: the hypothesis leaves out the only answer.
theorem smallOfLarge ∀ (n: Nat) (large: 0 < n): Effect.Always (x => x = 7) (small n) := match n with
  | Succ m => y => Empty.impossible y

-- Not warned of: it says that there is no result.
theorem neverAnswers ∀ (n: Nat): Effect.Always (_ => Void) (either n) := match n with
  | 0 => y => Empty.impossible y
  | Succ m => y => Empty.impossible y

-- Warned of: nothing to try but itself.
def closed: {Fail} Nat := Fail.fail "no"

theorem closedSpec: Effect.Always (x => x < 0) closed := y => match y with | ()

-- Warned of: it fails whatever it reads.
def asks: {IO, Fail} Nat :=
  let line := IO.readLine ()
  Fail.fail "no"

theorem asksSpec: Effect.Always (x => x < 0) asks := line => y => match y with | ()

-- Not warned of: whether it answers depends on what it reads.
def asksWell (n: Nat): {IO, Fail} Nat :=
  let line := IO.readLine ()
  if line == Some "x" then n else Fail.fail "no"

theorem asksWellSpec ∀ (n: Nat): Effect.Always (_ => Unit) (asksWell n) := Effect.alwaysUnit (asksWell n)

-- Not warned of: it runs out of steps on every number but 0.
def countdown (acc: Nat): Nat → Nat
  | 0 => acc
  | Succ k => countdown (acc + 1) k

def slow (n: Nat): {Fail} Nat := match countdown 0 (n * 100000000) with
  | 77 => 1
  | _ => Fail.fail "slow"

theorem slowSpec ∀ (n: Nat): Effect.Always (_ => Unit) (slow n) := Effect.alwaysUnit (slow n)

-- No input tried gives an answer, but `rareExample` applies the theorem where
-- there is one.
def rare (n: Nat): {Fail} Nat := Fail.need (if n * n == 15241578750190521 then Some 1 else None) "rare"

theorem rareSpec ∀ (n: Nat):
    Effect.Always (x => (if n * n == 15241578750190521 then Some 1 else None) = Some x) (rare n) :=
  Fail.needSpec (if n * n == 15241578750190521 then Some 1 else None) "rare"

theorem rareExample: (if 123456789 * 123456789 == 15241578750190521 then Some 1 else None) = Some 1 :=
  rareSpec 123456789
