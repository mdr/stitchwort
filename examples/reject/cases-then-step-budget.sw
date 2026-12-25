-- expect-error: E-CASES-BUDGET
-- The steps of a `cases` go on `t` here, not on its splits: the error says so,
-- and in which case they ran out. In the first theorem that is before any
-- split; in the second, `t` takes most of the steps each time it is tried.
import Std (Bool, Nat)

--| Zero, found by two to the `n` additions.
def slowZero (n: Nat) (b: Bool): Nat := match n with
  | 0 => 0
  | Succ m => slowZero m b + slowZero m (!b)

theorem atOnce ∀ (a b: Bool): Bool.xor a b = Bool.xor b a := cases then (byComputing: slowZero 23 b = 0)

theorem caseByCase ∀ (a b: Bool): Bool.xor a b = Bool.xor b a := cases then (byComputing: slowZero 18 b = 0)
