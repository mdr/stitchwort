-- A membership in something big and closed: is it computed when the file is checked?
import Std (Bool, List, Map, Nat, Set, Text)
def primes: Set Nat := ((2 ..< 3000).filter (n => !((2 ..< 60).any (d => d < n && n % d == 0)))).toSet
def table: List Nat := (0 ..< 20000).map (n => n * n % 9973)
def words: Set Text := ("a b c d e f g h i j k l m n o p q r s t u v w x y z".split " ").toSet
def isPrime (n: Nat): Nat := if n ∈ primes then 1 else 0
def isPrimeAnd (n: Nat): Bool := n ∈ primes && n > 5
def isPrimeAuto (n k: Nat): Nat := if n ∈ primes && k ≠ 0 then n % k else 0
def inTable (n: Nat): Nat := if n ∈ table then 1 else 0
def inTableG (n: Nat): Nat := match n with
  | k if k ∈ table => 1
  | _ => 2
def inline (n: Nat): Nat := if n ∈ (0 ..< 20000).map (n => n * n % 9973) then 1 else 0
def inlineS (n: Nat): Nat := if n ∈ ((0 ..< 3000).map (n => n * n % 9973)).toSet then 1 else 0
def inlineClosed (n: Nat): Nat := if 77 ∈ ((0 ..< 3000).map (n => n * n % 9973)).toSet then n else 0
def inlineClosedAnd (n: Nat): Bool := 77 ∈ ((0 ..< 3000).map (n => n * n % 9973)).toSet && n < 5
def word (t: Text): Nat := if t ∈ words then 1 else 0
def longRange (n: Nat): Nat := if n ∈ 0 ..< 100000000 then 1 else 0
def longRangeN (n: Nat): Nat := if n ∉ 0 ..< 100000000 then 1 else 0
def longRangeAnd (n k: Nat): Nat := if n ∈ 0 ..< 100000000 && k ≠ 0 then n % k else 0
def longRangeClosed (n k: Nat): Nat := if 5000000 ∈ 0 ..< 100000000 then n else 0
def longRangeClosedG (n k: Nat): Nat := match n with
  | 0 => 1
  | _ if 5000000 ∈ 0 ..< 100000000 => n
  | _ => 0
def longRangeAuto (k: Nat) (h: 0 < k): Nat := if 5000000 ∈ 0 ..< 100000000 then 5 % k else 0
theorem closedProof ∀ (k: Nat): (if 5000000 ∈ 0 ..< 100000000 then k else 0) = k := byComputing
theorem closedProof2 ∀ (k: Nat): k ≤ k := if 5000000 ∈ 0 ..< 100000000 then byComputing else byComputing
theorem closedProof3 ∀ (k: Nat) (h: k ≤ 3): k ≤ 4 := if 5000000 ∈ 0 ..< 100000000 then arithmetic else arithmetic
theorem closedProof4 ∀ (k: Nat) (h: k ≤ 3): k ≤ 4 := if k ∈ 0 ..< 100000000 then arithmetic else arithmetic
theorem closedProof5 ∀ (k: Nat) (h: k ≤ 3): k ≤ 4 := if k ∈ 0 ..< 100000000 then cases else cases
theorem closedProof6 ∀ (k: Nat) (h: k ≤ 3): k ≤ 4 := if 50 ∈ 0 ..< 100000000 then byFacts [Nat.leSucc] else cases
