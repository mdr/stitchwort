-- expect-error: E-UNKNOWN-FIELD
-- `.fst` is a pair's field, not a conjunction's: the message lists `And`'s
-- fields, `left` and `right`, and suggests the one meant.

theorem leftOf (p: Prop) (q: Prop) (h: p ∧ q): p := h.fst
