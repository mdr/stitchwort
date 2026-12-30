-- An equation of two different literals has no proofs, so `()` matches it,
-- however far in they differ (SW-9220). The equal ones are in
-- soundness/absurd-equal-literals.sw.
import Std (Int, List, Nat, Text, Void)

theorem texts: "a" = "b" → Void
  | ()

theorem longer: "ab" = "abc" → Void
  | ()

theorem noText: "" = "a" → Void
  | ()

theorem outsideAscii: "あ" = "い" → Void
  | ()

theorem characters: 'あ' = 'い' → Void
  | ()

theorem numbers: 1000 = 2000 → Void
  | ()

theorem oneMore: 1000000 = 1000001 → Void
  | ()

theorem negative: (-1000: Int) = -2000 → Void
  | ()

theorem lists: ["a", "b"] = ["a", "c"] → Void
  | ()

theorem inPair: (1000, "x") = (1000, "y") → Void
  | ()

-- Each side computes to a literal.
theorem computed: "a" ++ "b" = "ac" → Void
  | ()

theorem computedRight: "ac" = "a" ++ "b" → Void
  | ()

-- What comes before the variable differs already.
theorem beforeVariable ∀ (t: Text): ["a", t] = ["b", "c"] → Void
  | ()

-- Any goal, data too.
def anyNumber: "yes" = "no" → Nat
  | ()
