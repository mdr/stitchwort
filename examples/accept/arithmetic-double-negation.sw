-- `arithmetic` and `auto` read `¬¬p` as `p` where `p` is an equation or a
-- comparison of `Nat`s or `Int`s, which are decided: the `else` of
-- `if h: n != 0` holds `h: ¬(n ≠ 0)`, which is `n = 0`.

import Std (Int, Nat, Option)

type Zero = { n: Nat, ok: n = 0 }

def zero (n: Nat): Option Zero := if h: n != 0 then None else Some { n, ok = arithmetic [h] }

theorem natEqual ∀ (a b: Nat) (h: ¬(a ≠ b)): a = b := arithmetic

theorem natLess ∀ (a b: Nat) (h: ¬¬(a < b)): a + 1 ≤ b := arithmetic

theorem natLessEq ∀ (a b: Nat) (h: ¬¬(a ≤ b)): a < b + 1 := arithmetic

theorem intEqual ∀ (a b: Int) (h: ¬(a ≠ b)): a = b := arithmetic

theorem intLess ∀ (a b: Int) (h: ¬¬(a < b)): a + 1 ≤ b := arithmetic

theorem intLessEq ∀ (a b: Int) (h: ¬¬(a ≤ b)): a < b + 1 := arithmetic

def needsZero (n: Nat) [auto ok: n = 0]: Nat := n

def byAuto (n: Nat) (h: ¬(n ≠ 0)): Nat := needsZero n
