-- expect-error: E-TYPE-MISMATCH
-- Two proofs of one proposition are the same; two propositions are not:
-- `q l` is no proof of `other l`.
type AndThen (p: Prop) (q: p → Prop): Prop =
  | BothThen (left: p) (right: q left)

theorem wrong ∀ [p: Prop] [q other: p → Prop] (h: AndThen p q) (at: p): other at := match h with
  | BothThen l r => r
