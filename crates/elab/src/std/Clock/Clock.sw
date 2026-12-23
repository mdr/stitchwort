--| `Clock`: the time of day, as an ability. Code that reads the time says
--| `{Clock}` in its row; `main` puts the real clock on with [`Clock.real`],
--| and a test puts on one it controls, [`Clock.fixed`] or [`Clock.ticking`].
--|
--|   def stamp (line: Text): {Clock} Text := "${(Clock.now ()).toMillis} ${line}"
--|
--|   test "stamped" := Clock.fixed (Instant.ofMillis 7) (() => stamp "hello") == "7 hello"
--|
--|   def main(): {IO} () := Clock.real (() => IO.print (stamp "started"))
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

--| Reading the time.
ability Clock where
  now: () → {Clock} Instant -- the time now

--| Runs `prog` on the host's clock, the time of day as the machine has it,
--| as finely as the host tells it (JavaScript, to the millisecond). That
--| clock can be set, so a later reading may be earlier; under
--| [`IO.simulate`] every reading is the start of 1970.
def Clock.real (prog: () → {Clock, IO | e} a): {IO | e} a :=
  handle prog() with
    | return result => result
    | Clock.now _, resume => resume (Instant.ofMicros (IO.host ("clock.now", Host.Wire.Absent)).asNat)

--| Runs `prog` on a clock that has stopped at `at`.
def Clock.fixed (at: Instant) (prog: () → {Clock | e} a): {e} a :=
  handle prog() with
    | return result => result
    | Clock.now _, resume => resume at

--| Runs `prog` on a clock that reads `start`, then moves on by `stepMicros`
--| microseconds at each reading.
def Clock.ticking (start: Instant) (stepMicros: Nat) (prog: () → {Clock | e} a): {e} a :=
  let run: Nat → {e} a :=
    handle prog() with
      | return result => _ => result
      | Clock.now _, resume => at => resume (Instant.ofMicros at) (at + stepMicros)
  run start.toMicros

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

test "Clock.fixed: every reading is the same" :=
  Clock.fixed (Instant.ofMillis 7) Clock.twice == (Instant.ofMillis 7, Instant.ofMillis 7)

test "Clock.ticking: each reading moves the clock on by the step" :=
  Clock.ticking (start := Instant.ofSeconds 1) (stepMicros := 5) Clock.twice
    == (Instant.ofMicros 1000000, Instant.ofMicros 1000005)

test "Clock.real under IO.simulate reads the start of 1970" :=
  (IO.simulate [] (() => Clock.real Clock.twice)).snd == (Instant.ofMicros 0, Instant.ofMicros 0)
