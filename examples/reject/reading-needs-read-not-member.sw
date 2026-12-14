-- expect-error: E-TYPE-MISMATCH
-- A fact `xs.contains x = False` reads in two layers (`(List.decMem x xs).holds
-- = False`, then `x ∉ xs`); the note names the whole reading, which one
-- `.read` gives, never the intermediate fact.
import Std (Bool, List)

theorem absent ∀ (x: Nat) (xs: List Nat) (missing: xs.contains x = False): x ∉ xs := missing
