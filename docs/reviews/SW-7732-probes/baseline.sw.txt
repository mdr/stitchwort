import Std (Nat, Bool, List, Option, Exists, Decidable)

-- 0: parameters
theorem t0 ∀ (p: Prop) (q: p → Prop) (a b: p) (x: q a): q b := x
-- 1: a lambda's parameters
theorem t1 ∀ (p: Prop) (q: p → Prop): (a: p) → (b: p) → q a → q b := (a b x => x)
-- 2: under a function type on both sides
theorem t2 ∀ (p: Prop) (q: p → Prop) (f: (a: p) → (b: p) → q a): (a: p) → (b: p) → q b := f
-- 3: lambdas compared inside types
theorem t3 ∀ (p: Prop) (s: (p → p) → Prop) (k: p) (x: s (h => h)): s (h => k) := x
-- 4: clauses
theorem t4 ∀ (p: Prop) (q: p → Prop): (a: p) → (b: p) → q a → q b
  | a, b, x => x
-- 5: an `if h:`
def t5 (n: Nat) (q: n < 5 → Prop) (k: n < 5) (x: q k) (d: Nat): Nat := if h: n < 5 then (let y: q h := x; 1) else d
-- 5b: its else
def t5b (n: Nat) (q: ¬(n < 5) → Prop) (k: ¬(n < 5)) (x: q k) (d: Nat): Nat := if h: n < 5 then d else (let y: q h := x; 1)
-- 6: a let
theorem t6 ∀ (p: Prop) (q: p → Prop) (a: p) (x: q a): q a :=
  let b: p := a
  let y: q b := x
  y
-- 7: an existence's parts
theorem t7 ∀ (p: Prop) (q: p → Prop) (k: p) (e: ∃ (n: Nat) => p) (x: q k): Nat = Nat := match e with
  | Witness n h =>
    let y: q h := x
    byComputing
-- 8: a conjunction's parts by match, and by projection
theorem t8 ∀ (p r: Prop) (q: p → Prop) (k: p) (both: p ∧ r) (x: q k): q both.left := x
theorem t8b ∀ (p r: Prop) (q: p → Prop) (k: p) (both: p ∧ r) (x: q k): Nat = Nat := match both with
  | Both l _ =>
    let y: q l := x
    byComputing
-- 9: a local theorem's parameters
theorem t9 ∀ (p: Prop) (q: p → Prop) (k: p) (x: q k): Nat = Nat :=
  theorem inner ∀ (a: p): q a := x
  byComputing
-- 10: a local def's parameters
def t10 (p: Prop) (q: p → Prop) (k: p) (x: q k): Nat :=
  def inner (a: p): q a := x
  1
-- 11: implicit and auto parameters
theorem t11 ∀ (p: Prop) (q: p → Prop) [a: p] [auto b: p] (x: q a): q b := x
-- 12: a match's equation
def t12 (n: Nat) (q: (m: Nat) → n = m → Prop) (d: Nat): Nat := match e: n with
  | 0 => d
  | Succ m => d
-- 13: pattern let on a pair of proofs
theorem t13 ∀ (p r: Prop) (q: p → Prop) (k: p) (both: p ∧ r) (x: q k): Nat = Nat :=
  let Both l _ := both
  let y: q l := x
  byComputing
