-- `auto` and `byFacts` prove `x ∈ a ..< b` and `x ∉ a ..< b` from the bounds,
-- and use one that is known, whatever the ends are (SW-8752).
import Std (Int, List, Nat)

def minutes: List Nat := 0 ..< 1440

-- An `[auto]` argument.
def ofDay (n: Nat) [auto h: n ∈ minutes]: Nat := n / 60
def ofYear (day: Int) [auto h: day ∈ 1 ..= 366]: Int := day
def ofWeek (day: Nat) [auto h: day ∈ 0 ..< 7]: Nat := day
def longAfter (n: Nat) [auto h: n ∉ 0 ..< 1000]: Nat := n
def below (n: Nat) [auto h: n < 1000]: Nat := n
def atLeast (n: Nat) [auto h: 1000 ≤ n]: Nat := n

def hour (n: Nat) (h: n < 1440): Nat := ofDay n
def spring (day: Int) (from: 60 ≤ day) (to: day < 152): Int := ofYear day
def weekday (day: Nat) (h: day < 5): Nat := ofWeek day
def later (n: Nat) (h: 1000 ≤ n): Nat := longAfter (n + 1)
def member (n: Nat) (h: n ∈ 0 ..< 1000): Nat := below n
def outside (n: Nat) (h: n ∉ 0 ..< 1000): Nat := atLeast n
def outsideWeek (n: Nat) (h: n ∉ 0 ..< 7) (k: n ≠ 7): Nat := longAfter (n + 992)

-- `byFacts`.
theorem inside ∀ (n: Nat) (h: n < 1000): n ∈ 0 ..< 1000 := byFacts
theorem days ∀ (x: Int) (h: 1 ≤ x ∧ x ≤ 200): x ∈ 1 ..= 366 ∧ x < 201 := byFacts
theorem notInside ∀ (n: Nat) (h: 1000 ≤ n): n ∉ 0 ..< 1000 := byFacts
theorem past ∀ (n: Nat) (h: n ∉ 0 ..< 1000): 1000 ≤ n := byFacts
theorem wider ∀ (n: Nat) (h: n ∈ 0 ..< 500): n ∈ 0 ..< 1000 := byFacts
theorem short ∀ (n: Nat) (h: n < 3): n ∈ 0 ..< 5 := byFacts
theorem ruled ∀ (p: Nat → Prop) (n: Nat) (rule: ∀ (k: Nat) => k ∈ minutes → p k) (h: n < 60): p n := byFacts
theorem usesArithmetic: 1 < 2 := arithmetic
