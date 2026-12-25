-- A conjunction on the left of `&&` tells the right side each of its parts,
-- where one at least is a proposition: a chained comparison, `(a && b) && c`,
-- a membership among them. A part that is a `Bool` `c` says `c = True`.
import Std (Bool, List, Nat)

def between (n: Nat) (use: n ≤ 6 → Bool): Bool := 1 <= n <= 5 && use (arithmetic)

def atLeast (n: Nat) (use: 0 < n → Bool): Bool := 1 <= n <= 5 && use (arithmetic)

def grouped (a b: Nat) (use: a + b ≤ 8 → Bool): Bool := (a <= 5 && b <= 3) && use (arithmetic)

def deeper (a b c: Nat) (use: a + b + c ≤ 9 → Bool): Bool := ((a <= 5 && b <= 3) && c <= 1) && use (arithmetic)

def groupedMember (n: Nat) (xs: List Nat) (flag: Bool) (use: n ∈ xs → Bool): Bool := (n ∈ xs && flag) && use (byFacts)

def groupedFlag (n: Nat) (flag: Bool) (use: flag = True → Bool): Bool := (n <= 5 && flag) && use (byFacts)

def isSmall (n: Nat) [auto small: n ≤ 5]: Bool := n != 3

def asked (n: Nat): Bool := 1 <= n <= 5 && isSmall n

def inIf (n: Nat) (use: n ≤ 6 → Bool): Nat := if 1 <= n <= 5 && use (arithmetic) then 1 else 2

theorem betweenRuns: [0, 1, 5, 6].map (n => between n (_ => True)) = [False, True, True, False] := byComputing
theorem askedRuns: [0, 2, 3, 6].map asked = [False, True, False, False] := byComputing
theorem inIfRuns: [0, 2].map (n => inIf n (_ => True)) = [2, 1] := byComputing
