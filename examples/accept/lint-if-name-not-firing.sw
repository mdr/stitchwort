-- None of these `if h:` names can go: `h` is an argument, is split by
-- `cases`, or is used beside an `arithmetic [h]`; or a tactic reads it that
-- wouldn't get the fact of a bare `if` on a `Bool` test in a definition; or,
-- in a `decreasing` definition, a recursive call's proof reads `h`.
import Std (Nat)

theorem fromLess ∀ (a b: Nat) (h: a < b): a ≤ b := arithmetic

def argument (a b: Nat): Nat :=
  if h: a < b then
    let known: a ≤ b := fromLess a b h
    1
  else 2

theorem argumentAndList ∀ (a b: Nat): a ≤ b ∨ b ≤ a := if h: a < b then Inl (fromLess a b h) else Inr arithmetic [h]

theorem splitIt ∀ (a b: Nat): a ≤ b ∨ b ≤ a := if h: a < b ∨ b ≤ a then cases h then arithmetic else arithmetic

-- `cases` and `byFacts` don't ask a bare `if` on a `Bool` for its fact.
def boolCases (a b: Nat): Nat :=
  if h: a < b ∨ b < a then
    let apart: a ≠ b := cases
    1
  else 2

def boolByFacts (a b: Nat): Nat :=
  if h: a == b then
    let same: a = b := byFacts
    1
  else 2

-- Nor does a `cases` before the `arithmetic` that would.
def boolCasesFirst (a b: Nat): Nat :=
  if h: a < b ∨ b < a then
    let apart: a ≠ b := cases
    let turned: b ≠ a := arithmetic [h]
    1
  else 2

-- The recursive call's proof reads `h`: unnamed, it would give `half` a
-- `%plain` form and another `half.unfold`, so another hash and other goals.
def half (n: Nat): Nat
    decreasing n
:=
  if h: n < 2 then 0 else half (n - 2) + 1
