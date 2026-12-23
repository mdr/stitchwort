-- A clock as a library would declare it under ../host-abilities.md: the
-- ability, two fakes, and a law the fakes are proved to keep. All of it is
-- today's language; only the `host` line (in the comment) is new.
namespace Probe

import Std (IO, Nat)

--| A moment, in milliseconds since 1970.
type Instant = new Nat

-- Proposed:  host ability Clock where …   Today it is a plain ability, so
-- nothing can perform it for real.
ability Clock where
  now: () → {Clock} Instant

--| A clock that has stopped.
def Clock.fixed (at: Instant) (prog: () → {Clock | e} a): {e} a :=
  handle prog() with
    | return result => result
    | Clock.now _, resume => resume at

--| A clock that reads `start`, then moves on by `step` at each reading.
def Clock.ticking (start step: Nat) (prog: () → {Clock | e} a): {e} a :=
  let run: Nat → {e} a :=
    handle prog() with
      | return result => _ => result
      | Clock.now _, resume => at => resume (Instant at) (at + step)
  run start

--| The law's subject: two readings, one after the other.
def Clock.twice (): {Clock} (Instant, Instant) := (Clock.now (), Clock.now ())

--| How long a piece of work took.
def timed (work: () → {Clock | e} a): {Clock | e} (a, Nat) :=
  let before := Clock.now ()
  let result := work ()
  (result, (Clock.now ()).value - before.value)

--| A line with the time it was written.
def stamp (line: Text): {Clock} Text := "${(Clock.now ()).value} ${line}"

test "stamped" := Clock.fixed (Instant 7) (() => stamp "hello") == "7 hello"

--| The law, for the stopped clock: it reads the same twice.
theorem Clock.fixedTwice ∀ (at: Instant): Clock.fixed at Clock.twice = (at, at) := byComputing

--| The law, for the ticking clock: it never goes back. The real clock is
--| assumed to keep it; nothing can prove that.
theorem Clock.tickingNeverGoesBack ∀ (start step: Nat):
    (Clock.ticking start step Clock.twice).fst.value ≤ (Clock.ticking start step Clock.twice).snd.value :=
  arithmetic

test "work that reads the clock twice in between took three steps" :=
  (Clock.ticking (start := 1000) (step := 5) (() => timed (() => (Clock.now (), Clock.now ())))).snd == 15

def main(): {IO} () := IO.print "took ${(Clock.ticking (start := 1000) (step := 5) (() => timed (() => 42))).snd} ms"
