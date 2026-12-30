-- `rewrite` finds a closed constant (`Float.Model.pow2 1074`) that a type
-- written on a `let`, a `calc` step or a local theorem computes to a numeral
-- (SW-3874), and `algebra` takes 31-digit constants.
namespace RewriteFoldedConstant

import Std (Eq, Float, Nat)

theorem inLet ∀ (v: Nat) (p: Nat → Prop)
    (h: Float.Model.pow2 1074 = v * 9007199254740992) (q: p (Float.Model.pow2 1074)):
    p (v * 9007199254740992) :=
  let r: p (Float.Model.pow2 1074) := q
  rewrite h at r then r

theorem computed ∀ (v x: Nat)
    (h: Float.Model.pow2 1074 = v * 9007199254740992)
    (q: x = Float.Model.pow2 1074):
    x = v * 9007199254740992 :=
  let r: x = Float.Model.pow2 (1000 + 74) := q
  rewrite h at r then r

theorem inCalc ∀ (v x: Nat)
    (h: Float.Model.pow2 1074 = v * 9007199254740992)
    (q: x = Float.Model.pow2 1074):
    x * 2 = v * 9007199254740992 * 2 :=
  calc x * 2
    _ = Float.Model.pow2 1074 * 2 := rewrite q
    _ = v * 9007199254740992 * 2 := rewrite h

theorem spread ∀ (x y: Nat): y * (x + 1000000000000000000000000000000) = x * y + y * 1000000000000000000000000000000 :=
  algebra
