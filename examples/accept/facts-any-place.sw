-- A definition that doesn't check is checked again, its `byFacts`es searching
-- further, wherever its error is (SW-8340). The `rewrite`s below try two
-- places, and what they report is the first: that `ok`, or `arithmetic`,
-- isn't about it. The `byFacts` failed at the second, where all else checked.

import Std (List)

type Loan = { book: Nat, reader: Nat }

type Sums (a b: Nat) (low: Prop) = { ok: a = b, small: low }

def pin (a b: Nat) (low: Prop) (sums: Sums a b low): Nat := 1

theorem tuple ∀ (x: Nat) (xs: List Nat) (low: Prop) (free: Nat → Bool) (saved: Loan → Prop)
    (b r: Nat) (rule: ∀ (new: Loan) => free new.book = True → saved new → low)
    (out: free b = True) (done: saved { book = b, reader = r })
    (ok: x + xs.sum + 1 = 1 + xs.sum + x):
    [x, ..xs].sum + 1 = [1, ..xs].sum + x ∧ low :=
  rewrite List.sumCons, List.sumCons then (ok, byFacts)

theorem both ∀ (x: Nat) (xs: List Nat) (low: Prop) (free: Nat → Bool) (saved: Loan → Prop)
    (b r: Nat) (rule: ∀ (new: Loan) => free new.book = True → saved new → low)
    (out: free b = True) (done: saved { book = b, reader = r })
    (ok: x + xs.sum + 1 = 1 + xs.sum + x):
    [x, ..xs].sum + 1 = [1, ..xs].sum + x ∧ low :=
  rewrite List.sumCons, List.sumCons then Both ok (byFacts)

theorem computed ∀ (x: Nat) (xs: List Nat) (low: Prop) (free: Nat → Bool) (saved: Loan → Prop)
    (b r: Nat) (rule: ∀ (new: Loan) => free new.book = True → saved new → low)
    (out: free b = True) (done: saved { book = b, reader = r }):
    [x, ..xs].sum + 1 = [1, ..xs].sum + x ∧ low :=
  rewrite List.sumCons, List.sumCons then (arithmetic, byFacts)

def record (x: Nat) (xs: List Nat) (low: Prop) (free: Nat → Bool) (saved: Loan → Prop)
    (b r: Nat) (rule: ∀ (new: Loan) => free new.book = True → saved new → low)
    (out: free b = True) (done: saved { book = b, reader = r })
    (ok: x + xs.sum + 1 = 1 + xs.sum + x):
    Sums ([x, ..xs].sum + 1) ([1, ..xs].sum + x) low :=
  rewrite List.sumCons, List.sumCons then { ok = ok, small = byFacts }

def swapped (x: Nat) (xs: List Nat) (low: Prop) (free: Nat → Bool) (saved: Loan → Prop)
    (b r: Nat) (rule: ∀ (new: Loan) => free new.book = True → saved new → low)
    (out: free b = True) (done: saved { book = b, reader = r })
    (ok: x + xs.sum + 1 = 1 + xs.sum + x):
    Sums ([x, ..xs].sum + 1) ([1, ..xs].sum + x) low :=
  rewrite List.sumCons, List.sumCons then { small = byFacts, ok = ok }

def inLet (x: Nat) (xs: List Nat) (low: Prop) (free: Nat → Bool) (saved: Loan → Prop)
    (b r: Nat) (rule: ∀ (new: Loan) => free new.book = True → saved new → low)
    (out: free b = True) (done: saved { book = b, reader = r })
    (ok: x + xs.sum + 1 = 1 + xs.sum + x):
    Sums ([x, ..xs].sum + 1) ([1, ..xs].sum + x) low :=
  rewrite List.sumCons, List.sumCons then (let k := 1; { ok = ok, small = byFacts })

theorem statement ∀ (x: Nat) (xs: List Nat) (low: Prop) (free: Nat → Bool) (saved: Loan → Prop)
    (b r: Nat) (rule: ∀ (new: Loan) => free new.book = True → saved new → low)
    (out: free b = True) (done: saved { book = b, reader = r })
    (ok: x + xs.sum + 1 = 1 + xs.sum + x):
    pin
      ([x, ..xs].sum + 1)
      ([1, ..xs].sum + x)
      low
      (rewrite List.sumCons, List.sumCons then { ok = ok, small = byFacts })
      = 1 :=
  byComputing

-- Here the second place checks without a further search, but the `_` it
-- settles is another number than what comes after is about: the first place's.
def pick (rel: Nat → Nat → Nat → Prop) (a b k: Nat) (ok: rel a b k): Nat := k

type Tag (n: Nat) = { n: Nat }

def tag (rel: Nat → Nat → Nat → Prop) (a b k: Nat) (ok: rel a b k): Tag k := { n = k }

theorem witness ∀ (x: Nat) (xs: List Nat) (low: Nat → Nat → Prop) (rel: Nat → Nat → Nat → Prop)
    (mk: ∀ (a b: Nat) => low a b → rel a b (a * b)) (free: Nat → Bool) (saved: Loan → Prop)
    (b r: Nat) (rule: ∀ (new: Loan) => free new.book = True → saved new → low (x + xs.sum) ([1, ..xs].sum))
    (out: free b = True)
    (done: saved { book = b, reader = r }) (ok: low (x + xs.sum) (1 + xs.sum))
    (q: Nat → Prop) (good: q ((x + xs.sum) * [1, ..xs].sum)):
    ∃ (k: Nat) => rel ([x, ..xs].sum) ([1, ..xs].sum) k ∧ q k :=
  Witness _ (rewrite List.sumCons, List.sumCons then mk _ _ (byFacts), good)

def data (x: Nat) (xs: List Nat) (low: Nat → Nat → Prop) (rel: Nat → Nat → Nat → Prop)
    (mk: ∀ (a b: Nat) => low a b → rel a b (a * b)) (free: Nat → Bool) (saved: Loan → Prop)
    (b r: Nat) (rule: ∀ (new: Loan) => free new.book = True → saved new → low (x + xs.sum) ([1, ..xs].sum))
    (out: free b = True)
    (done: saved { book = b, reader = r }) (ok: low (x + xs.sum) (1 + xs.sum)):
    Tag ((x + xs.sum) * [1, ..xs].sum) :=
  let made := tag rel ([x, ..xs].sum) ([1, ..xs].sum) _ (rewrite List.sumCons, List.sumCons then mk _ _ (byFacts))
  made

def measured (rel: Nat → Nat → Nat → Prop) (low: Nat → Nat → Prop) (x: Nat) (xs: List Nat) (free: Nat → Bool)
    (saved: Loan → Prop)
    (b r: Nat) (rule: ∀ (new: Loan) => free new.book = True → saved new → low (x + xs.sum) ([1, ..xs].sum))
    (out: free b = True)
    (done: saved { book = b, reader = r }) (ok: low (x + xs.sum) (1 + xs.sum))
    (of: Nat → Nat → Nat) (mk: ∀ (a b: Nat) => low a b → rel a b (of a b))
    (less: ∀ (m: Nat) => of (x + xs.sum) ([1, ..xs].sum) < Succ m) (m: Nat):
    Nat
    decreasing m
:=
  match m with
    | Zero => 0
    | Succ n =>
      measured rel low x xs free saved b r rule out done ok of mk less
        (pick rel ([x, ..xs].sum) ([1, ..xs].sum) _ (rewrite List.sumCons, List.sumCons then mk _ _ (byFacts)))
        [decreasing := less n]

def under (rel: Nat → Nat → Nat → Prop) (goal: Prop) (k: Nat) (f: rel 0 0 k → goal): Tag k := { n = k }

def underBinder (x: Nat) (xs: List Nat) (low: Nat → Nat → Prop) (rel: Nat → Nat → Nat → Prop) (end: Nat → Nat → Prop)
    (mk: ∀ (a b: Nat) => low a b → rel 0 0 (a * b) → end a b) (free: Nat → Bool) (saved: Loan → Prop)
    (b r: Nat) (rule: ∀ (new: Loan) => free new.book = True → saved new → low (x + xs.sum) ([1, ..xs].sum))
    (out: free b = True)
    (done: saved { book = b, reader = r }) (ok: low (x + xs.sum) (1 + xs.sum)):
    Tag ((x + xs.sum) * [1, ..xs].sum) :=
  let made := under rel (end ([x, ..xs].sum) ([1, ..xs].sum)) _ (k =>
    (rewrite List.sumCons, List.sumCons then mk _ _ (byFacts) k))
  made
