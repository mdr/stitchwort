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
