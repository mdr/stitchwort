-- expect-error: E-UNSOLVED
-- A bounded binder's variable has its range's element type (D3841); the
-- empty list doesn't fix one, and the note says where to write it.
def Vacuous: Prop := ∀ (x ∈ []) => True
