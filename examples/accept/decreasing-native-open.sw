-- A number native reads a folded `decreasing` call that computes to a
-- number, looking at its arguments in order and stopping at the first that
-- is no number (SW-5987, SW-6002): on open terms, where the native can't
-- run, a call read before that point is the number in the stuck result, and
-- one after it stays the call as written. The differential test checks that
-- the two evaluators agree on each of these.

import Std (Nat)

def big (n: Nat): Nat
    decreasing n
:=
  if 0 < n then big (n / 2) else 1000000000000

-- `1000000000000 - y`: read, then stuck on `y`.
def bigMinus (y: Nat): Nat := big 3 - y

-- Shown as `m * 1000000000000 + 1000000000000`: `Succ m` has a number's
-- head, so `*` reads `big 3` too, and its shortcut for `(k + m) * n` runs.
def succTimes (m: Nat): Nat := Succ m * big 3

-- `y * big 3`: stopped at `y`, so `big 3` is never looked at.
def timesBig (y: Nat): Nat := y * big 3

-- `big y * 5`: `big y` unfolds but is stuck, so it stays as written.
def bigOpenTimes (y: Nat): Nat := big y * 5

-- `Nat.divFuel`'s three arguments, each read up to the first unknown:
-- `Succ (Nat.divStep (1000000000000 <= y) 999999999998 y 1000000000000)`,
-- `Nat.divStep (1000000000000 <= y) 999999999999 y (big 3)` and
-- `Nat.divFuel y (big 3) (big 3)`.
def divAllRead (y: Nat): Nat := Nat.divFuel (big 3) (big 3 + y) (big 3)
def divStopsAtN (y: Nat): Nat := Nat.divFuel (big 3) y (big 3)
def divStopsAtFuel (y: Nat): Nat := Nat.divFuel y (big 3) (big 3)
