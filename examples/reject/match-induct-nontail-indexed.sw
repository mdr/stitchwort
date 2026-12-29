-- expect-error: E-NO-INDUCT
-- A recursive call inside a `match` that isn't in tail position gets its
-- induction hypothesis under the alternative, with the equation `e = C
-- fields` as a premise (function-induct-nontail-match.sw). Here `e` is a
-- `Vec`, whose length the alternative refines, so the two sides would have
-- different types: a call on what the alternative binds, `s`, gets none, and
-- the error says why. (One on anything else does: function-induct-vec.sw.)
import Std (Nat, Vec)

def everyOther: Vec Nat n → Nat
  | [] => 0
  | [a, ..r] =>
    a
      + (match r with
        | [] => 0
        | [_, ..s] => everyOther s)

theorem everyOtherPositive ∀ [n: Nat] (xs: Vec Nat n): everyOther xs ≥ 0 := match induct (everyOther xs) with
  | eq1 => arithmetic
  | eq2 n a r ih => arithmetic
