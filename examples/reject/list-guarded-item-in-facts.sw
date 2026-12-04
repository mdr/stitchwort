-- expect-error: E-PARSE
-- The facts of `arithmetic` are one term each: no guarded items.
import Std (Nat)

theorem small ∀ (a: Nat) (h: a < 2): a < 3 := arithmetic [h, if True => h]
