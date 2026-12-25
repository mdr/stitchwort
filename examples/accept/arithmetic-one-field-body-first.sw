-- `arithmetic` reads a type of one number as its number only where the
-- definition doesn't check without, so it never changes one that does
-- (SW-8311). Each `arithmetic` below fails at first where `h`, read so, would
-- prove it, and what is around it goes on from the failure: the `rewrite`
-- tries another place, the `match` checks its arms again with its equation.

import Std (Date, List)

type Metres = { count: Nat }

type Same (a b: Nat) = { n: Nat, ok: a = b }

type Small (n: Nat) =
  | Known (k: Nat) (ok: n ≤ 6)
  | Either (first: n ≤ 6 ∨ 6 < n)

theorem same ∀ (n: Nat): (7 <= n) = (7 <= n) := byComputing

-- What `moved` and `movedDays` are: the places are the first sum on each side.
def movedTwin (x: Nat) (xs: List Nat)
    (ok: x + xs.sum + 1 = 1 + xs.sum + x):
    Same ([x, ..xs].sum + 1) ([1, ..xs].sum + x) :=
  rewrite List.sumCons x xs, List.sumCons 1 xs then { n = 1, ok = ok }

def moved (x: Nat) (xs: List Nat) (a b: Metres)
    (h: a = b)
    (low: a.count = [1, ..xs].sum)
    (high: b.count = 1 + xs.sum):
    Same ([x, ..xs].sum + 1) ([1, ..xs].sum + x) :=
  rewrite List.sumCons, List.sumCons then { n = 1, ok = arithmetic }

theorem movedSame ∀ (x: Nat) (xs: List Nat) (a b: Metres)
    (h: a = b)
    (low: a.count = [1, ..xs].sum)
    (high: b.count = 1 + xs.sum)
    (ok: x + xs.sum + 1 = 1 + xs.sum + x):
    moved x xs a b h low high = movedTwin x xs ok :=
  byComputing

def movedDays (x: Nat) (xs: List Nat) (due today: Date)
    (h: due = today)
    (low: due.days = [1, ..xs].sum.toInt)
    (high: today.days = (1 + xs.sum).toInt):
    Same ([x, ..xs].sum + 1) ([1, ..xs].sum + x) :=
  rewrite List.sumCons, List.sumCons then { n = 1, ok = arithmetic }

theorem movedDaysSame ∀ (x: Nat) (xs: List Nat) (due today: Date)
    (h: due = today)
    (low: due.days = [1, ..xs].sum.toInt)
    (high: today.days = (1 + xs.sum).toInt)
    (ok: x + xs.sum + 1 = 1 + xs.sum + x):
    movedDays x xs due today h low high = movedTwin x xs ok :=
  byComputing

-- The hash snapshots hold this to the `match` that has its equation.
def arm (n: Nat) (a b: Metres) (h: a ≤ b) (low: a.count = n) (high: b.count = 6): Small n := match 7 <= n with
  | False => Known 1 (arithmetic)
  | True => Either (cases then (same n))
