-- Where a `cases` that fails tells the proof around it something, an
-- impossible value in scope (`e: Empty`) doesn't make it succeed (SW-7740):
-- it would leave an unknown that nothing else works out (`E-UNSOLVED`).
import Std (Bool, Empty, Nat)

type Pt = { a: Nat, b: Nat }

-- The goal's `_` isn't known until `arithmetic` is given it, so the `cases`
-- waits.
def three (e: Empty) (f: Pt): Nat :=
  let p := g => (let q := (cases then (arithmetic: g.a + 1 = 1 + g.a): g.a + 1 = _); 3)
  p f

theorem withAnyNumber ∀ [k: Nat] (b: Bool) (h: k = 5): (b ∧ True) = b := cases

-- The outer `cases` tries `t`, whose `k` nothing says; `t` fails, and it
-- splits `b` instead.
theorem unknownInGoal ∀ (e: Empty) (b: Bool): (b ∧ True) = b := cases then withAnyNumber b cases

theorem withUnusedNumber ∀ [k: Nat] (b: Bool) (h: 4 = 5): (b ∧ True) = b := cases

-- The inner `cases`' own goal, `4 = 5`, holds no unknown, but `t` has one.
theorem unknownElsewhere ∀ (e: Empty) (b: Bool): (b ∧ True) = b := cases then withUnusedNumber b cases

-- In the outer one's last try, the inner one may use the impossible value.
theorem innerImpossible ∀ (p: Prop) (proves: (Empty → 4 = 5) → p): p := cases then proves (e => cases)
