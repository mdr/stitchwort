-- expect-error: E-TYPE-MISMATCH
-- A bounded binder ranges over a list, a set, a map, a bag or a bimap (D3841); a number is
-- none of them. The error says what the range is for.
def Small (n: Nat): Prop := ∀ (x ∈ n) => x < 10
