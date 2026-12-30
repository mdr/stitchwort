-- expect-error: E-UNKNOWN-FIELD
-- Why a record with such a field has no `T.ext` (SW-9183).
type Joiner (f: Type → Type): Type 1 = { flatten: ∀ [a: Type] => f (f a) → f a }

theorem same ∀ (x y: Joiner List): x = y := Joiner.ext x y
