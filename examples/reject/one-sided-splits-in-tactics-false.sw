-- expect-error: E-CASES
-- As accept/one-sided-splits-in-tactics.sw, with a sum that needn't be 8: more
-- splits don't prove what isn't so.
import Std (Bool, Nat)

theorem byCases ∀ (t: Bool) (a b c d e f g: Nat)
    (ha: a ≠ 0) (hb: b ≠ 0) (hc: c ≠ 0) (hd: d ≠ 0) (he: e ≠ 0) (hf: f ≠ 0) (hg: g ≠ 0):
    (if t then 8 else 6) ≤ a + b + c + d + e + f + g := cases
