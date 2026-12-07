-- Lexicographic measures of three and four parts: `decreasing (m1, m2,
-- m3)` says that each recursive call makes `m1` smaller; or keeps it and
-- makes `m2` smaller; or keeps both and makes `m3` smaller. Parts after the
-- one that got smaller may grow. A call's proof is a `Nat.LexLess3`
-- (`Nat.LexLess4` for four parts): `First h`, `Second byComputing h` or
-- `Third byComputing byComputing h`; `arithmetic` finds one, and `auto`
-- finds one from a guard in scope, as for a pair.
--
--   $ stitchwort run examples/accept/decreasing-lex-triple.sw
--   minutes: 1590
--   ticks: 1111
--   rounds: 9

import Std (IO, Nat, Set)

-- Three counters, guard style: count the minutes down a clock of days,
-- hours and minutes. When the hour drops, the minutes start again at 59:
-- the third part grows while the second gets smaller.
def minutesLeft (days hours minutes: Nat): Nat
    decreasing (days, hours, minutes)
:=
  let earlierMinute := minutes - 1
  let earlierHour := hours - 1
  let earlierDay := days - 1
  if fewerMinutes: earlierMinute < minutes then 1 + minutesLeft days hours earlierMinute
  else if fewerHours: earlierHour < hours then 1 + minutesLeft days earlierHour 59
  else if fewerDays: earlierDay < days then 1 + minutesLeft earlierDay 23 59
  else 0

test "minutesLeft" := minutesLeft 0 0 0 == 0 ∧ minutesLeft 0 2 30 == 150 ∧ minutesLeft 1 2 30 == 1590

-- Tests and `byComputing` compute through the three fuels.
theorem anHour: minutesLeft 0 1 0 = 60 := byComputing

-- The same with the proofs written out, by constructor: the first part
-- that got smaller, after a `byComputing` for each part before it that
-- stayed the same.
def countDown (a b c: Nat): Nat
    decreasing (a, b, c)
:=
  match a, b, c with
    | a, b, Succ k => 1 + countDown a b k [decreasing := Nat.LexLess3.Third byComputing byComputing (Nat.leRefl k)]
    | a, Succ j, Zero => 1 + countDown a j 9 [decreasing := Nat.LexLess3.Second byComputing (Nat.leRefl j)]
    | Succ i, Zero, Zero => 1 + countDown i 9 9 [decreasing := Nat.LexLess3.First (Nat.leRefl i)]
    | Zero, Zero, Zero => 0

test "countDown" := countDown 0 0 5 == 5 ∧ countDown 0 1 0 == 10 ∧ countDown 1 0 0 == 100

-- `f.unfold` is the definition's own equation.
theorem countDownStep ∀ (a b k: Nat): countDown a b (Succ k) = 1 + countDown a b k := countDown.unfold a b (Succ k)

-- A theorem recursing on the same triple, making the call `countDown`
-- makes.
theorem countDownAtLeast ∀ (a b c: Nat): c ≤ countDown a b c
    decreasing (a, b, c)
:=
  rewrite countDown.unfold a b c then
    match a, b, c with
      | a, b, Succ k => arithmetic [countDownAtLeast a b k [decreasing := arithmetic]]
      | a, Succ j, Zero => arithmetic
      | Succ i, Zero, Zero => arithmetic
      | Zero, Zero, Zero => arithmetic

-- Four parts, an odometer counting down; `arithmetic` finds each proof.
def ticks (a b c d: Nat): Nat
    decreasing (a, b, c, d)
:=
  if dz: d = 0 then
    if cz: c = 0 then
      if bz: b = 0 then if az: a = 0 then 0 else 1 + ticks (a - 1) 9 9 9 [decreasing := arithmetic]
      else 1 + ticks a (b - 1) 9 9 [decreasing := arithmetic]
    else 1 + ticks a b (c - 1) 9 [decreasing := Nat.LexLess4.Third byComputing byComputing (arithmetic)]
  else 1 + ticks a b c (d - 1) [decreasing := Nat.LexLess4.Fourth byComputing byComputing byComputing (arithmetic)]

test "ticks" := ticks 0 0 0 3 == 3 ∧ ticks 1 1 1 1 == 1111

-- Parts from a record's fields and a set's size, as a work list might
-- have: a round budget, the items still pending, and the steps left in
-- this round. Taking an item off `pending` starts the steps again from
-- `width`; a new round refills `pending`.
type Work = { rounds: Nat, pending: Set Nat, steps: Nat, width: Nat }

def Work.run (work: Work): Nat
    decreasing (work.rounds, work.pending.size, work.steps)
:=
  if more: 0 < work.steps then Work.run { work | steps = work.steps - 1 }
  else
    match work.pending.toList with
      | [item, ..others] =>
        let rest := work.pending.remove item
        if fewer: rest.size < work.pending.size then 1 + Work.run { work | pending = rest, steps = work.width } else 0
      | [] =>
        if again: 0 < work.rounds then 1 + Work.run { work | rounds = work.rounds - 1, pending = Set.fromList [1, 2] }
        else 0

test "Work.run" := Work.run { rounds = 2, pending = Set.fromList [1, 2, 3], steps = 1, width = 4 } == 9

def main(): {IO} () :=
  IO.print ("minutes: " ++ Nat.toText (minutesLeft 1 2 30))
  IO.print ("ticks: " ++ Nat.toText (ticks 1 1 1 1))
  IO.print ("rounds: " ++ Nat.toText (Work.run { rounds = 2, pending = Set.fromList [1, 2, 3], steps = 1, width = 4 }))
