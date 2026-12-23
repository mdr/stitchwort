-- A named condition joined by `∧`, `∨` or `↔` is decided without computing
-- the lists in it, as one without them is: `zeros 50000` is too deep to
-- write out.
import Std (Decidable, List, Nat)

def zeros (n: Nat): List Nat := match n with
  | 0 => []
  | Succ m => [0, ..zeros m]

def andLeft (n: Nat): Nat := if h: zeros 50000 = [] ∧ n = 1 then 1 else 0

def andRight (n: Nat): Nat := if h: n = 1 ∧ zeros 50000 = [] then 1 else 0

def orLeft (n: Nat): Nat := if h: zeros 50000 = [] ∨ n = 1 then 1 else 0

def orRight (n: Nat): Nat := if h: n = 1 ∨ zeros 50000 = [] then 1 else 0

def iffRight (n: Nat): Nat := if h: n = 1 ↔ zeros 50000 = [] then 1 else 0

def underNot (n: Nat): Nat := if h: ¬(n = 1 ∧ zeros 50000 = []) then 1 else 0

def nested (n: Nat): Nat := if h: (n = 1 ∨ zeros 50000 = []) ∧ n ≠ 2 then 1 else 0

def member (n: Nat): Nat := if h: 1 ∈ zeros 50000 ∧ n = 1 then 1 else 0

def beside (n: Nat): Nat := if h: zeros 50000 = [] ∧ n + 1 = 3 then 1 else 0

def letBound (n: Nat): Nat :=
  let xs := zeros 50000
  if h: n = 1 ∧ xs = [] then 1 else 0

test "each side counts" :=
  [andLeft 1, andRight 1, orLeft 1, orRight 1, iffRight 1, underNot 1, nested 1, member 1, beside 2, letBound 1]
    = [0, 0, 1, 1, 0, 1, 1, 0, 0, 0]

-- The only instance for a conjunction mentions the same number twice, so it
-- fits the condition as written, not with its two operands apart.
def Above (n: Nat): Prop := ∀ (m: Nat) => n < m

instance decAboveZero (n: Nat): Decidable (Above n ∧ n = 0) := Decidable.no (both => Nat.notLtZero n (both.left 0))

def neither (n: Nat): Nat := if h: Above (n * 2) ∧ n * 2 = 0 then 1 else 0

test "the conjunction's own instance" := neither 0 = 0

-- A proof that unfolds a function with such a condition.
def step (x n: Nat): Nat := if h: x + 1 < n ∧ x ≠ 3 then x + 1 else x

theorem stepOf ∀ (x n: Nat) (small: x + 1 < n) (other: x ≠ 3): step x n = x + 1 := cases

-- One whose membership and equation test the same number, `3 = b`.
def slow (n: Nat): Nat := match n with
  | 0 => 3
  | Succ m => slow m

def pick (a b: Nat): Nat := if h: a * 2 < b ∧ b ∈ [slow 2, slow a, 8] ∨ slow 4 = b then a else b

theorem pickOf ∀ (a b: Nat) (small: a * 2 < b) (eight: b = 8): pick a b = a := cases
