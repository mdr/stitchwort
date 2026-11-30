-- `arithmetic` on `new` types over `Nat` and `Int` (docs/proposals/microtypes-2.md,
-- stage 2): `a.value` is the atom for `a`, an equation between two values
-- of the type is one between their `.value`s (both as a goal and as a
-- fact), the order is the field's, and `Seconds n` has the value `n`.
import Std (Int, Nat)

type Seconds = new Nat
type Score = new Int

theorem lessValue ∀ (a b c: Seconds) (h: a < b): a.value < b.value := arithmetic
theorem lessTrans ∀ (a b c: Seconds) (h1: a < b) (h2: b < c): a < c := arithmetic
theorem ofValues ∀ (a b: Seconds) (h: a.value = b.value): a = b := arithmetic
theorem toValues ∀ (a b: Seconds) (h: a = b): a.value ≤ b.value := arithmetic
theorem built ∀ (a: Seconds) (n: Nat) (h: a = Seconds n): a.value = n := arithmetic
theorem antisymm ∀ (a b: Seconds) (h: a ≤ b) (h2: b ≤ a): a = b := arithmetic
theorem eqTrans ∀ (a b c: Seconds) (h1: a = b) (h2: b = c): a = c := arithmetic

-- Mixed with ordinary linear terms over the values.
theorem gap ∀ (a b: Seconds) (h: a.value + 3 < b.value): a < b := arithmetic
theorem stepUp ∀ (a b: Seconds) (h: a < b): a.value + 1 ≤ b.value := arithmetic
theorem sumBound ∀ (a b c: Seconds) (h1: a < b) (h2: b.value + c.value ≤ 10): a.value + c.value < 10 := arithmetic

-- Disequalities, as facts and as goals.
theorem neLess ∀ (a b: Seconds) (h: a ≠ b) (h2: a ≤ b): a < b := arithmetic
theorem lessNe ∀ (a b: Seconds) (h: a < b): a ≠ b := arithmetic

-- Facts that contradict each other prove any equation.
theorem impossible ∀ (a: Seconds) (h: a.value + 1 ≤ 0): a = Seconds 7 := arithmetic

-- The same on `Int`.
theorem scoreTrans ∀ (a b c: Score) (h1: a < b) (h2: b < c): a < c := arithmetic
theorem scoreOfValues ∀ (a b: Score) (h: a.value = b.value): a = b := arithmetic
theorem scoreAntisymm ∀ (a b: Score) (h: a ≤ b) (h2: b ≤ a): a = b := arithmetic
theorem scoreBuilt ∀ (a: Score) (h: a = Score (-3)): a.value + 3 = 0 := arithmetic
theorem scoreNeLess ∀ (a b: Score) (h: a ≠ b) (h2: a ≤ b): a < b := arithmetic
