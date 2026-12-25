-- A proof written in the right side of `&&` or `||` may rest on the left side,
-- as an `auto` argument there may: the right side of `a && b` is checked
-- knowing `a`, and that of `a || b` knowing `¬a`.
import Std (Bool, IO, List, Nat)

def isSmall (n: Nat) (small: n ≤ 6): Bool := n != 3

theorem wider ∀ (n: Nat) (h: n ≤ 5): n ≤ 6 := arithmetic

def written (n: Nat): Bool := n <= 5 && isSmall n (arithmetic)

def orElse (n: Nat): Bool := 7 <= n || isSmall n (arithmetic)

def byFact (n: Nat) (use: n ≤ 5 → Bool): Bool := n <= 5 && use (byFacts)

def byName (n: Nat): Bool := n <= 5 && isSmall n (wider n (byFacts))

theorem writtenRuns: [2, 3, 6].map written = [True, False, False] := byComputing
theorem orElseRuns: [2, 3, 8].map orElse = [True, False, True] := byComputing

-- In a chain, each side knows every one before it.
def chain (n m: Nat) (use: n + m ≤ 12 → Bool): Bool := n <= 5 && m <= 6 && use (arithmetic)

def mixed (n m: Nat) (use: n + m ≤ 12 → Bool): Bool := n <= 5 && (7 <= m || use (arithmetic))

-- The condition of an `if`, and an arm's guard.
def inIf (n: Nat): Nat := if n <= 5 && isSmall n (arithmetic) then 1 else 2

def inGuard (n: Nat): Nat := match n with
  | 0 => 1
  | m if m <= 5 && isSmall m (arithmetic) => m
  | _ => 0

-- The proof may be deeper in the right side: in an arm, where the `match` may
-- be on what the fact is about, or in a function.
def inArm (n m: Nat): Bool :=
  n <= 5
    && (match m with
      | 0 => isSmall n (arithmetic)
      | _ => True)

def matched (n: Nat): Bool :=
  n <= 5
    && (match n with
      | 0 => True
      | Succ k => isSmall k (arithmetic))

def inFunction (n: Nat) (xs: List Nat): Bool := n <= 5 && xs.any (x => isSmall n (arithmetic))

-- A right side that performs.
def asks (n: Nat) (ask: n ≤ 6 → {IO} Bool): {IO} Bool := n <= 5 && ask (arithmetic)

-- A proof that needs nothing of the left leaves the plain `&&` on `Bool`s.
def notNeeded (n: Nat): Bool := n <= 5 && isSmall 2 (arithmetic)

theorem plain ∀ (n: Nat): notNeeded n = (n <= 5 && True) := byComputing
