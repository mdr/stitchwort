-- A `byFacts` in a type's or an interface's declaration searches further as
-- one in a definition does: only where the declaration doesn't check without
-- (SW-8340).

import Std (List)

def use (n: Nat) (ok: n ≤ 6): Nat := n

-- Here none checks without: `rule` needs `h` read as `p n = False`.
type Constructor (n: Nat) (p: Nat → Bool) (h: ¬(p n = True)) (rule: p n = False → n ≤ 6) =
  | Built (is: use n (byFacts) = n)
  | Empty

type Field (n: Nat) (p: Nat → Bool) (h: ¬(p n = True)) (rule: p n = False → n ≤ 6) = {
  is: use n (byFacts) = n
}

type Parameter (n: Nat) (p: Nat → Bool) (h: ¬(p n = True)) (rule: p n = False → n ≤ 6) (is: use n (byFacts) = n) =
  | Any

type Index (n: Nat) (p: Nat → Bool) (h: ¬(p n = True)) (rule: p n = False → n ≤ 6): (use n (byFacts) = n) → Type =
  | At (is: use n (byFacts) = n): Index n p h rule is

interface Law (a: Type) = {
  small: a → Nat → Bool,
  is: ∀ (x: a) (n: Nat) (h: ¬(small x n = True)) (rule: small x n = False → n ≤ 6) => use n (byFacts) = n
}

def built (n: Nat) (p: Nat → Bool) (h: ¬(p n = True)) (rule: p n = False → n ≤ 6): Constructor n p h rule :=
  Built byComputing

def at (n: Nat) (p: Nat → Bool) (h: ¬(p n = True)) (rule: p n = False → n ≤ 6): Index n p h rule byComputing :=
  At byComputing

-- So does one in a `decreasing` measure.
def atMost (n k: Nat) (ok: n ≤ 6): Nat := k

def down (n: Nat) (p: Nat → Bool) (h: ¬(p n = True)) (rule: p n = False → n ≤ 6) (k: Nat): Nat
    decreasing (atMost n k (byFacts))
:=
  if zero: k = 0 then 0 else down n p h rule (k - 1)

-- And here each does. The `rewrite` tries the sum on the left for both of its
-- rules first, where only a further search closes the `byFacts`, and then the
-- one on each side, which `ok` closes. Were it to stop at the first, these
-- would say something else, which the definitions at the end don't show.
type Same (a b: Nat) = { n: Nat, ok: a = b }

def same (a b: Nat) (s: Same a b): Same a b := s

def twin (x: Nat) (xs: List Nat) (ok: x + xs.sum + 1 = 1 + xs.sum + x): Same ([x, ..xs].sum + 1) ([1, ..xs].sum + x) :=
  rewrite List.sumCons x xs, List.sumCons 1 xs then { n = 1, ok = ok }

type KeptConstructor (x: Nat) (xs: List Nat) (p: Bool) (h: ¬(p = True))
    (rule: p = False → x + xs.sum + 1 = [1, ..xs].sum + x) (ok: x + xs.sum + 1 = 1 + xs.sum + x) =
  | Hold
      (is: same
    ([x, ..xs].sum + 1)
    ([1, ..xs].sum + x)
    (rewrite List.sumCons, List.sumCons then { n = 1, ok = byFacts })
    = twin x xs ok)
  | None

type KeptField (x: Nat) (xs: List Nat) (p: Bool) (h: ¬(p = True))
    (rule: p = False → x + xs.sum + 1 = [1, ..xs].sum + x) (ok: x + xs.sum + 1 = 1 + xs.sum + x) = {
  is: same ([x, ..xs].sum + 1) ([1, ..xs].sum + x) (rewrite List.sumCons, List.sumCons then { n = 1, ok = byFacts })
    = twin x xs ok
}

type KeptParameter (x: Nat) (xs: List Nat) (p: Bool) (h: ¬(p = True))
    (rule: p = False → x + xs.sum + 1 = [1, ..xs].sum + x) (ok: x + xs.sum + 1 = 1 + xs.sum + x)
    (is: same ([x, ..xs].sum + 1) ([1, ..xs].sum + x) (rewrite List.sumCons, List.sumCons then { n = 1, ok = byFacts })
      = twin x xs ok) =
  | Some

type KeptIndex (x: Nat) (xs: List Nat) (p: Bool) (h: ¬(p = True)) (rule: p = False → x + xs.sum + 1 = [1, ..xs].sum + x)
    (ok: x + xs.sum + 1 = 1 + xs.sum + x): (same
      ([x, ..xs].sum + 1)
      ([1, ..xs].sum + x)
      (rewrite List.sumCons, List.sumCons then { n = 1, ok = byFacts })
      = twin x xs ok) → Type =
  | Is: KeptIndex x xs p h rule ok byComputing

interface KeptLaw (a: Type) = {
  is: ∀ (k: a) (x: Nat) (xs: List Nat) (p: Bool) (h: ¬(p = True)) (rule: p = False
    → x + xs.sum + 1 = [1, ..xs].sum + x) (ok: x + xs.sum + 1 = 1 + xs.sum + x) => same
    ([x, ..xs].sum + 1)
    ([1, ..xs].sum + x)
    (rewrite List.sumCons, List.sumCons then { n = 1, ok = byFacts })
    = twin x xs ok
}

def constructor (x: Nat) (xs: List Nat) (p: Bool)
    (h: ¬(p = True))
    (rule: p = False → x + xs.sum + 1 = [1, ..xs].sum + x)
    (ok: x + xs.sum + 1 = 1 + xs.sum + x):
    KeptConstructor x xs p h rule ok :=
  Hold byComputing

def field (x: Nat) (xs: List Nat) (p: Bool)
    (h: ¬(p = True))
    (rule: p = False → x + xs.sum + 1 = [1, ..xs].sum + x)
    (ok: x + xs.sum + 1 = 1 + xs.sum + x):
    KeptField x xs p h rule ok :=
  { is = byComputing }

def parameter (x: Nat) (xs: List Nat) (p: Bool)
    (h: ¬(p = True))
    (rule: p = False → x + xs.sum + 1 = [1, ..xs].sum + x)
    (ok: x + xs.sum + 1 = 1 + xs.sum + x):
    KeptParameter x xs p h rule ok byComputing :=
  Some

instance KeptLaw.bool: KeptLaw Bool := { is = k x xs p h rule ok => byComputing }
