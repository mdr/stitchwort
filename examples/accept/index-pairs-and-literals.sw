-- Matches without cases that are empty: the accepted programs nearest to the
-- refused ones in soundness/index-pair-*.sw, index-projection.sw,
-- index-two-projections.sw and index-literal-*.sw.
import Std (Char, Text)

-- A pair is the pair of its halves (soundness/index-pair-rebuilt.sw).
theorem rebuilt ∀ (p: (Nat, Nat)): p = (p.fst, p.snd) := byComputing

-- Pairs whose first halves conflict aren't equal
-- (soundness/index-pair-swapped.sw).
theorem apart: ∀ (n m: Nat) => (Succ n, m) = (0, m) → Void
  | n, m, ()

-- Whatever the field's first half is, its successor isn't 0
-- (soundness/index-projection.sw).
type After: Nat → Type = | MkAfter (q: (Nat, Nat)): After (Succ q.fst)

def noneAtZero: After 0 → Void
  | ()

-- (soundness/index-two-projections.sw)
type After2: Nat → Nat → Type =
  | MkAfter2 (p: (Nat, Nat)): After2 (Succ p.fst) p.snd

def noneAtZeroOne: After2 0 1 → Void
  | ()

-- An index that is a variable pair is solved, and its halves with it.
type AtPair: (Nat, Nat) → Type = | ZeroOne: AtPair (0, 1)

def second (p: (Nat, Nat)) (v: AtPair p): p.snd = 1 := match v with | ZeroOne => byComputing

-- Compact values that differ (soundness/index-literal-computed.sw,
-- soundness/index-literal-stuck.sw).
type IsA: Char → Type = | A: IsA 'a'

type IsT: Text → Type = | T: IsT "ab"

type IsP: (Nat, Text) → Type = | P: IsP (1, "x")

def otherChar: IsA 'b' → Void
  | ()

def otherText: IsT "ac" → Void
  | ()

def otherNumber: IsP (0 + 2, "x") → Void
  | ()
