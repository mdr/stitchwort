-- expect-warning: L-IF-NAME-UNUSED
-- The branches of an `if` have its condition in scope without a name, and
-- `arithmetic` reads every fact in scope, so an `if h:` whose `h` is only
-- listed in `arithmetic [h]` needs no name. The lint `if-name-unused` (a
-- hint) says so, and its fix drops `h:` and the listed `h`, keeping the
-- other items of a list. The `else` branch's `h` is the negated condition,
-- dropped the same way. Uses of `h` as an argument are out of scope: `auto`
-- could fill those, but this lint doesn't look.
import Std (List, Nat)

def gap (a b: Nat): Nat :=
  if h: a < b then
    let ordered: a ≤ b := arithmetic [h]
    b - a
  else 0

def shifted (a: Nat) (xs: List Nat): List Nat := xs.map (x =>
  if h: x < a then
    let ordered: x ≤ a := arithmetic [h]
    a - x
  else 0)

def midpoint (a b: Nat): Nat :=
  if h: a ≤ b ∧ b < 100 then
    let small: a < 100 := arithmetic [h]
    (a + b) / 2
  else a

-- A `Bool` test gives a bare `if`'s branches its fact when an `arithmetic`
-- in them needs it.
def apartOr (a b: Nat): Nat :=
  if h: a < b ∨ b < a then
    let apart: a ≠ b := arithmetic [h]
    1
  else 2

theorem orderTotal ∀ (a b: Nat): a < b ∨ ¬(a < b) := if h: a < b then Inl arithmetic [h] else Inr arithmetic [h]

theorem productSplit ∀ (a b c: Nat): b * a < c ∨ c ≤ b * a :=
  if h: a * b < c then Inl arithmetic [h, Nat.mulComm a b] else Inr arithmetic [Nat.mulComm a b, h]

theorem lineTotal ∀ (n: Nat): n = 0 ∨ n > 0 :=
  if h: n = 0 then Inl arithmetic [h]
  Inr arithmetic
