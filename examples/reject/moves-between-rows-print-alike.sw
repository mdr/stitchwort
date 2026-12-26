-- expect-error: E-REFL
-- A call not known yet, moved to more abilities in two steps on one side and
-- in one on the other. The moves aren't printed, so both sides compute to `c
-- ()`: the message says how each was moved (SW-8545). With a known call the
-- two are equal: `onceKnown`, which checks. For a handler over a database it
-- names the library's law, and for any other, where one side is moved once,
-- `Effect.passesInto`, which proves it: `twoStepsProved` checks. A type mismatch
-- over such a call says the same.
import Std (Clock, Effect, Entropy, Fail, Nat, Sql)

def withClock (c: () → {Fail} Nat) (): {Fail, Clock} Nat := c ()

def withEntropy (c: () → {Fail} Nat) (): {Fail, Entropy} Nat := c ()

def clockThenBoth (c: () → {Fail, Clock} Nat) (): {Fail, Clock, Entropy} Nat := c ()

def entropyThenBoth (c: () → {Fail, Entropy} Nat) (): {Fail, Clock, Entropy} Nat := c ()

def both (c: () → {Fail} Nat) (): {Fail, Clock, Entropy} Nat := c ()

def plusOne (c: () → {Fail, Clock, Entropy} Nat) (): {Fail, Clock, Entropy} Nat :=
  let n := c ()
  n + 1

theorem onceKnown: clockThenBoth (withClock (() => Fail.fail "no")) () = both (() => Fail.fail "no") () := byComputing

theorem twoSteps ∀ (c: () → {Fail} Nat): clockThenBoth (withClock c) () = both c () := byComputing

theorem twoStepsProved ∀ (c: () → {Fail} Nat): clockThenBoth (withClock c) () = both c () :=
  Effect.passesInto clockThenBoth cases

theorem twoWays ∀ (c: () → {Fail} Nat): clockThenBoth (withClock c) () = entropyThenBoth (withEntropy c) () :=
  byComputing

theorem insideMore ∀ (c: () → {Fail} Nat): plusOne (clockThenBoth (withClock c)) () = plusOne (both c) () := byComputing

type Shop = { total: Nat }

def shopWithClock (c: () → {Sql Shop} Nat) (): {Clock, Sql Shop} Nat := c ()

def shopWithBoth (c: () → {Clock, Sql Shop} Nat) (): {Clock, Entropy, Sql Shop} Nat := c ()

def shopAtOnce (c: () → {Sql Shop} Nat) (): {Clock, Entropy, Sql Shop} Nat := c ()

theorem handler ∀ (c: () → {Sql Shop} Nat): shopWithBoth (shopWithClock c) () = shopAtOnce c () := byComputing

theorem asTypes ∀ (c: () → {Fail} Nat) (p: (() → {Fail, Clock, Entropy} Nat) → Prop)
    (h: let clocked: () → {Fail, Clock} Nat := () => c (); p (() => clocked ())):
    p (() => c ()) :=
  h
