import Std (Fail, Nat, Option, Bool, List, Text)

type Small = { value: Nat, fits: value ≤ 10 }

-- both branches use the proof; the else one in a field
type Big = { value: Nat, over: ¬(value ≤ 10) }
type Either2 = | S (s: Small) | B (b: Big)
def split (n: Nat): Either2 := if h: n ≤ 10 then S { value = n, fits = h } else B { value = n, over = h }
def Either2.value: Either2 → Nat
  | S s => s.value
  | B b => b.value
theorem splitKeeps ∀ (n: Nat): (split n).value = n := cases

-- nested ifs, each keeping its proof
type Band = { value: Nat, low: 3 ≤ value, high: value ≤ 10 }
def band (n: Nat): Option Band := if l: 3 ≤ n then (if h: n ≤ 10 then Some { value = n, low = l, high = h } else None) else None
theorem bandKeeps ∀ (n: Nat) (b: Band) (found: band n = Some b): b.value = n := cases
theorem bandTakes ∀ (n: Nat) (l: 3 ≤ n) (h: n ≤ 10): (band n).map (.value) = Some n := cases

-- three parts
type Tri = { value: Nat, ok: 0 < value ∧ value ≤ 10 ∧ value ≠ 5 }
def tri (n: Nat): Option Tri := if h: 0 < n ∧ n ≤ 10 ∧ n ≠ 5 then Some { value = n, ok = h } else None
theorem triKeeps ∀ (n: Nat) (t: Tri) (found: tri n = Some t): t.value = n := cases

-- or
type Odd = { value: Nat, ok: value = 1 ∨ value = 3 }
def odd (n: Nat): Option Odd := if h: n = 1 ∨ n = 3 then Some { value = n, ok = h } else None
theorem oddKeeps ∀ (n: Nat) (t: Odd) (found: odd n = Some t): t.value = n := cases

-- a Bool test as the proposition
def isSmall (n: Nat): Bool := n < 4
type Tiny = { value: Nat, ok: isSmall value = True }
def tiny (n: Nat): Option Tiny := if h: isSmall n then Some { value = n, ok = h } else None
theorem tinyKeeps ∀ (n: Nat) (t: Tiny) (found: tiny n = Some t): t.value = n := cases

-- the same condition twice in one function
def twice (n: Nat): Option (Small, Small) := if h: n ≤ 10 then (if k: n ≤ 10 then Some ({ value = n, fits = h }, { value = n, fits = k }) else None) else None
theorem twiceKeeps ∀ (n: Nat) (a b: Small) (found: twice n = Some (a, b)): a.value = b.value := cases

-- the proof used at a computed type through a function
def mk (n: Nat) (h: n ≤ 10): Small := { value = n, fits = h }
def viaFn (n: Nat): Option Small := if h: n ≤ 10 then Some (mk n h) else None
theorem viaFnKeeps ∀ (n: Nat) (s: Small) (found: viaFn n = Some s): s.value = n := cases

-- two arguments
type Pair = { a: Nat, b: Nat, lt: a < b }
def pair (a b: Nat): Option Pair := if h: a < b then Some { a, b, lt = h } else None
theorem pairKeeps ∀ (a b: Nat) (p: Pair) (found: pair a b = Some p): p.a = a ∧ p.b = b := cases

-- in a list map
def smalls (xs: List Nat): List (Option Small) := xs.map (n => if h: n ≤ 10 then Some { value = n, fits = h } else None)
