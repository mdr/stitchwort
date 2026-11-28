-- expect-warning: L-CONJUNCTION-RECORD
-- A theorem concluding four or more facts joined by `∧`, and a proof taking
-- one apart three deep (`.right.right.left`), are what a proposition record
-- with a name for each fact is for (docs/proving-guide.md, "Writing
-- statements"). The lint `conjunction-record` is a hint with no fix: the
-- record and its field names are the author's.
import Std (Nat)

theorem small ∀ (a b c d: Prop) (ha: a) (hb: b) (hc: c) (hd: d): a ∧ b ∧ c ∧ d := (ha, hb, hc, hd)

theorem third ∀ (a b c d: Prop) (all: a ∧ b ∧ c ∧ d): c := all.right.right.left

-- Three facts, and a take-apart two deep, are left alone.
theorem three ∀ (a b c: Prop) (ha: a) (hb: b) (hc: c): a ∧ b ∧ c := (ha, hb, hc)

theorem second ∀ (a b c: Prop) (all: a ∧ b ∧ c): c := all.right.right
