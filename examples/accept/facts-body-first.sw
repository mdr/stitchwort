-- `byFacts` searches further only where the definition doesn't check
-- without, so it never changes one that does (SW-8340). Each `byFacts` below
-- fails at first where a further search would find a proof, and what is
-- around it goes on from the failure: the `rewrite` tries another place, the
-- `match` checks its arms again with its equation.

import Std (List)

type Loan = { book: Nat, reader: Nat }

type Same (a b: Nat) = { n: Nat, ok: a = b }

type Small (n: Nat) =
  | Known (k: Nat) (ok: n ≤ 6)
  | Either (first: n ≤ 6 ∨ 6 < n)

theorem same ∀ (n: Nat): (7 <= n) = (7 <= n) := byComputing

-- What `moved` and `movedNegated` are: the places are the first sum on each
-- side.
def movedTwin (x: Nat) (xs: List Nat)
    (ok: x + xs.sum + 1 = 1 + xs.sum + x):
    Same ([x, ..xs].sum + 1) ([1, ..xs].sum + x) :=
  rewrite List.sumCons x xs, List.sumCons 1 xs then { n = 1, ok = ok }

def moved (x: Nat) (xs: List Nat) (free: Nat → Bool) (saved: Loan → Prop) (b r: Nat)
    (rule: ∀ (new: Loan) => free new.book = True → saved new → x + xs.sum + 1 = [1, ..xs].sum + x)
    (out: free b = True) (done: saved { book = b, reader = r }):
    Same ([x, ..xs].sum + 1) ([1, ..xs].sum + x) :=
  rewrite List.sumCons, List.sumCons then { n = 1, ok = byFacts }

theorem movedSame ∀ (x: Nat) (xs: List Nat) (free: Nat → Bool) (saved: Loan → Prop) (b r: Nat)
    (rule: ∀ (new: Loan) => free new.book = True → saved new → x + xs.sum + 1 = [1, ..xs].sum + x)
    (out: free b = True) (done: saved { book = b, reader = r })
    (ok: x + xs.sum + 1 = 1 + xs.sum + x):
    moved x xs free saved b r rule out done = movedTwin x xs ok :=
  byComputing

def movedNegated (x: Nat) (xs: List Nat) (p: Bool)
    (h: ¬(p = True))
    (rule: p = False → x + xs.sum + 1 = [1, ..xs].sum + x):
    Same ([x, ..xs].sum + 1) ([1, ..xs].sum + x) :=
  rewrite List.sumCons, List.sumCons then { n = 1, ok = byFacts }

theorem movedNegatedSame ∀ (x: Nat) (xs: List Nat) (p: Bool)
    (h: ¬(p = True))
    (rule: p = False → x + xs.sum + 1 = [1, ..xs].sum + x)
    (ok: x + xs.sum + 1 = 1 + xs.sum + x):
    movedNegated x xs p h rule = movedTwin x xs ok :=
  byComputing

-- The hash snapshots hold these to the `match` that has its equation, which
-- `byFacts` closes by `arithmetic`.
def arm (n: Nat) (free: Nat → Bool) (saved: Loan → Prop) (b r: Nat)
    (rule: ∀ (new: Loan) => free new.book = True → saved new → n ≤ 6)
    (out: free b = True) (done: saved { book = b, reader = r }):
    Small n :=
  match 7 <= n with
    | False => Known 1 (byFacts)
    | True => Either (cases then (same n))

def armNegated (n: Nat) (p: Nat → Bool) (h: ¬(p n = True)) (rule: p n = False → n ≤ 6): Small n := match 7 <= n with
  | False => Known 1 (byFacts)
  | True => Either (cases then (same n))
