-- expect-error: E-PARSE
-- A bounded binder's variables are names, not a pattern (D3841); the note
-- shows the two ways to write it.
def Diagonal (pairs: List (Nat, Nat)): Prop := ∀ ((a, b) ∈ pairs) => a = b
