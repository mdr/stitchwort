-- A test whose branch uses its own proof (`if ok: p then … ok …`), replaced
-- by `True` where `p` is known: the branch keeps the proof of `p`, and any
-- two are equal. `rewrite ok`, `match e: p` and `cases` each take that step.
import Std (Nat)

type Span = { low: Nat, high: Nat, ok: low ≤ high }

def Span.read (low high: Nat): Option Span := if ok: low ≤ high then Some { low, high, ok } else None

theorem readBack ∀ (span: Span): Span.read span.low span.high = Some span := match span with
  | { low, high, ok } => rewrite ok

theorem byMatch ∀ (low high: Nat) (ok: low ≤ high): Span.read low high = Some { low, high, ok } :=
  match e: low ≤ high with | True => byComputing

theorem byCases ∀ (low high: Nat) (ok: low ≤ high): Span.read low high = Some { low, high, ok } := cases

-- In a hypothesis, whose new type holds the branch's proof.
theorem neverNone ∀ (low high: Nat) (ok: low ≤ high) (none: Span.read low high = None): Void :=
  rewrite ok at none then cases

-- The test's `False`, for the other branch.
theorem refused ∀ (low high: Nat) (over: (low <= high) = False): Span.read low high = None := rewrite over

-- One check inside another's branch, in either order.
type Pair = { a: Nat, b: Nat, small: a ≤ 5, ordered: a ≤ b }

def Pair.read (a b: Nat): Option Pair :=
  if small: a ≤ 5 then (if ordered: a ≤ b then Some { a, b, small, ordered } else None) else None

theorem outerFirst ∀ (a b: Nat) (small: a ≤ 5) (ordered: a ≤ b): Pair.read a b = Some { a, b, small, ordered } :=
  rewrite small, ordered

theorem innerFirst ∀ (a b: Nat) (small: a ≤ 5) (ordered: a ≤ b): Pair.read a b = Some { a, b, small, ordered } :=
  rewrite ordered, small

-- Two tests in one condition, a function's `Bool`, and a negation.
type Band = { low: Nat, high: Nat, ok: low ≤ high ∧ high ≤ 10 }

def Band.read (low high: Nat): Option Band := if ok: low ≤ high ∧ high ≤ 10 then Some { low, high, ok } else None

theorem both ∀ (low high: Nat) (ok: low ≤ high ∧ high ≤ 10): Band.read low high = Some { low, high, ok } :=
  rewrite ok.left, ok.right

theorem bothByCases ∀ (low high: Nat) (ok: low ≤ high ∧ high ≤ 10): Band.read low high = Some { low, high, ok } := cases

def isSmall (n: Nat): Bool := n < 10

type Small = { n: Nat, ok: isSmall n }

def Small.read (n: Nat): Option Small := if ok: isSmall n then Some { n, ok } else None

theorem smallBack ∀ (n: Nat) (ok: isSmall n): Small.read n = Some { n, ok } := rewrite ok

theorem smallByCases ∀ (n: Nat) (ok: isSmall n): Small.read n = Some { n, ok } := cases

type Named = { name: Text, ok: name ≠ "" }

def Named.read (name: Text): Option Named := if ok: name ≠ "" then Some { name, ok } else None

theorem namedBack ∀ (name: Text) (ok: name ≠ ""): Named.read name = Some { name, ok } := cases

-- Inside another `cases`: it is tried in each case, and taken last.
theorem inEachCase ∀ (n low high: Nat)
    (ok: low ≤ high):
    (match n with
      | 0 => Span.read low high
      | Succ k => Span.read low high)
      = Some { low, high, ok } :=
  cases n then rewrite ok
