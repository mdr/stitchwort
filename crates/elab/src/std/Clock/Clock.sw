--| `Clock`: the time of day, as an ability. Code that reads the time says
--| `{Clock}` in its row; `main` puts the real clock on with [`Clock.real`],
--| and a test puts on one it controls, [`Clock.fixed`] or [`Clock.ticking`].
--|
--|   import Std (Clock, Instant, IO)
--|
--|   def stamp (line: Text): {Clock} Text := "${(Clock.now ()).toMillis} ${line}"
--|
--|   test "stamped" := Clock.fixed (Instant.ofMillis 7) (() => stamp "hello") == "7 hello"
--|
--|   def main(): {IO} () := Clock.real (() => IO.print (stamp "started"))
--|
--| **Two clocks.** `now` is the time of day, for saying when something
--| happened; the machine's can be set, so it may jump either way. `elapsed`
--| only goes forward, so measure how long something took, or whether a
--| time limit has passed, as the difference of two `elapsed` readings.
--| `pause` waits; in a test it takes no time, and moves `elapsed` on.
-- (docs/proposals/host-abilities.md §5.1)

--| A moment: how long after the start of 1970 (UTC) it is, leap seconds not
--| counted. Make one with [`Instant.ofSeconds`], [`Instant.ofMillis`] or
--| [`Instant.ofMicros`], and read it with `toSeconds`, `toMillis` or
--| `toMicros`.
-- Held in microseconds, the resolution of a database's timestamps, which a
-- coarser unit would round. A record, not `new Nat`: a library file's `new`
-- type doesn't derive its order yet.
type Instant = { sinceEpoch: Nat }

--| The moment `micros` microseconds after the start of 1970.
def Instant.ofMicros (micros: Nat): Instant := { sinceEpoch = micros }

--| The moment `millis` milliseconds after the start of 1970.
def Instant.ofMillis (millis: Nat): Instant := { sinceEpoch = millis * 1000 }

--| The moment `seconds` seconds after the start of 1970.
def Instant.ofSeconds (seconds: Nat): Instant := { sinceEpoch = seconds * 1000000 }

--| Microseconds since the start of 1970.
def Instant.toMicros (instant: Instant): Nat := instant.sinceEpoch

--| Whole milliseconds since the start of 1970, rounded down.
def Instant.toMillis (instant: Instant): Nat := instant.sinceEpoch / 1000

--| Whole seconds since the start of 1970, rounded down.
def Instant.toSeconds (instant: Instant): Nat := instant.sinceEpoch / 1000000

--| A length of time: a time limit, or how long something took. Make one
--| with [`Duration.ofSeconds`], [`Duration.ofMillis`] or
--| [`Duration.ofMicros`], and read it with `toSeconds`, `toMillis` or
--| `toMicros`.
-- Held in microseconds, as an `Instant` is.
type Duration = { micros: Nat }

--| `micros` microseconds.
def Duration.ofMicros (micros: Nat): Duration := { micros = micros }

--| `millis` milliseconds.
def Duration.ofMillis (millis: Nat): Duration := { micros = millis * 1000 }

--| `seconds` seconds.
def Duration.ofSeconds (seconds: Nat): Duration := { micros = seconds * 1000000 }

--| The length in microseconds.
def Duration.toMicros (duration: Duration): Nat := duration.micros

--| The length in whole milliseconds, rounded down.
def Duration.toMillis (duration: Duration): Nat := duration.micros / 1000

--| The length in whole seconds, rounded down.
def Duration.toSeconds (duration: Duration): Nat := duration.micros / 1000000

--| Reading the time, and waiting.
ability Clock where
  now: () → {Clock} Instant -- the time of day now; it can be set, so a later reading may be earlier
  elapsed: () → {Clock} Duration -- how long since a moment fixed for the run; never less than an earlier reading
  pause: Duration → {Clock} () -- waits that long, at most a day; less if the program is asked to stop meanwhile

--| Runs `prog` on the host's clocks. `now` is the time of day as the
--| machine has it, as finely as the host tells it (JavaScript, to the
--| millisecond); that clock can be set, so a later reading may be earlier.
--| `elapsed` counts from the program's first reading of it, on a clock that
--| is never set. `pause` really waits, and returns early once the program
--| has been asked to stop (which nothing can do yet); under `--js` it waits
--| whole milliseconds, a part of one counting as one; in the playground, which can't wait, it stops
--| the run with "this runner can't perform `clock.pause`". Under
--| [`IO.simulate`] every reading is the start of 1970, nothing has elapsed
--| and a pause takes no time.
def Clock.real (prog: () → {Clock, IO | e} a): {IO | e} a :=
  handle prog() with
    | return result => result
    | Clock.now _, resume => resume (Instant.ofMicros (IO.host ("clock.now", Host.Wire.Absent)).asNat)
    | Clock.elapsed _, resume => resume (Duration.ofMicros (IO.host ("clock.elapsed", Host.Wire.Absent)).asNat)
    | Clock.pause length, resume =>
      let _ := IO.host ("clock.pause", Host.Wire.Number (OfNat length.toMicros))
      resume ()

--| Runs `prog` on a clock that has stopped at `at`: every `now` reads `at`.
--| No time passes but in a `pause`, which returns at once and moves
--| `elapsed` on by its length, so `elapsed` reads the total paused so far,
--| from nothing.
def Clock.fixed (at: Instant) (prog: () → {Clock | e} a): {e} a :=
  let run: Nat → {e} a :=
    handle prog() with
      | return result => _ => result
      | Clock.now _, resume => paused => resume at paused
      | Clock.elapsed _, resume => paused => resume (Duration.ofMicros paused) paused
      | Clock.pause length, resume => paused => resume () (paused + length.toMicros)
  run 0

--| Runs `prog` on a clock that reads `start`, then moves on by `stepMicros`
--| microseconds at each reading of `now`. A `pause` returns at once and
--| moves both `now` and `elapsed` on by its length; `elapsed` reads the
--| total paused so far, from nothing.
def Clock.ticking (start: Instant) (stepMicros: Nat) (prog: () → {Clock | e} a): {e} a :=
  let run: Nat → Nat → {e} a :=
    handle prog() with
      | return result => _ _ => result
      | Clock.now _, resume => at paused => resume (Instant.ofMicros at) (at + stepMicros) paused
      | Clock.elapsed _, resume => at paused => resume (Duration.ofMicros paused) at paused
      | Clock.pause length, resume => at paused => resume () (at + length.toMicros) (paused + length.toMicros)
  run start.toMicros 0

--| Two readings of `elapsed` with a pause between them.
def Clock.acrossPause (length: Duration) (): {Clock} (Duration, Duration) :=
  let before := Clock.elapsed ()
  Clock.pause length
  (before, Clock.elapsed ())

--| On a stopped clock, a pause moves `elapsed` on by exactly its length.
theorem Clock.fixedPause ∀ (at: Instant) (length: Duration):
    Clock.fixed at (Clock.acrossPause length) = (Duration.ofMicros 0, Duration.ofMicros length.toMicros) :=
  byComputing

--| Two readings, one after the other: what the laws below are about.
def Clock.twice (): {Clock} (Instant, Instant) := (Clock.now (), Clock.now ())

--| A stopped clock reads the same twice.
theorem Clock.fixedTwice ∀ (at: Instant): Clock.fixed at Clock.twice = (at, at) := byComputing

--| A ticking clock never goes back. Nothing proves this of [`Clock.real`]:
--| the host's answers are unknown to a proof.
theorem Clock.tickingNeverGoesBack ∀ (start: Instant) (stepMicros: Nat):
    (Clock.ticking start stepMicros Clock.twice).fst.toMicros
      ≤ (Clock.ticking start stepMicros Clock.twice).snd.toMicros :=
  arithmetic

test "Instant: the same moment in three units" :=
  Instant.ofSeconds 2 == Instant.ofMillis 2000 && Instant.ofMillis 2000 == Instant.ofMicros 2000000

test "Instant: coarser readings round down" :=
  ((Instant.ofMicros 1999999).toSeconds, (Instant.ofMicros 1999999).toMillis, (Instant.ofMicros 1999999).toMicros)
    == (1, 1999, 1999999)

test "Duration: the same length in three units, and coarser readings round down" :=
  Duration.ofSeconds 2 == Duration.ofMillis 2000
    && Duration.ofMillis 2000 == Duration.ofMicros 2000000
    && ((Duration.ofMicros 1999999).toSeconds, (Duration.ofMicros 1999999).toMillis) == (1, 1999)

test "Clock.fixed: two pauses, and elapsed is their sum while now stands still" :=
  Clock.fixed (Instant.ofMillis 7) (() =>
    Clock.pause (Duration.ofMillis 20)
    Clock.pause (Duration.ofSeconds 1)
    ((Clock.elapsed ()).toMillis, (Clock.now ()).toMillis))
    == (1020, 7)

test "Clock.ticking: a pause moves now and elapsed on by its length" :=
  Clock.ticking (start := Instant.ofSeconds 1) (stepMicros := 5) (() =>
    let first := Clock.now ()
    Clock.pause (Duration.ofMicros 100)
    (first.toMicros, (Clock.now ()).toMicros, (Clock.elapsed ()).toMicros))
    == (1000000, 1000105, 100)

test "Clock.real under IO.simulate: nothing elapses and a pause takes no time" :=
  (IO.simulate [] (() => Clock.real (Clock.acrossPause (Duration.ofSeconds 3600)))).snd
    == (Duration.ofMicros 0, Duration.ofMicros 0)

test "Clock.fixed: every reading is the same" :=
  Clock.fixed (Instant.ofMillis 7) Clock.twice == (Instant.ofMillis 7, Instant.ofMillis 7)

test "Clock.ticking: each reading moves the clock on by the step" :=
  Clock.ticking (start := Instant.ofSeconds 1) (stepMicros := 5) Clock.twice
    == (Instant.ofMicros 1000000, Instant.ofMicros 1000005)

test "Clock.real under IO.simulate reads the start of 1970" :=
  (IO.simulate [] (() => Clock.real Clock.twice)).snd == (Instant.ofMicros 0, Instant.ofMicros 0)
