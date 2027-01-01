-- expect-error: E-UNKNOWN-NAME
-- The rules of `rewrite repeatedly` need brackets: without them `repeatedly`
-- is a name, and the note says what to write (SW-9343).
import Std (List, Nat)

theorem three ∀ (a b c: List Nat): ((a ++ b) ++ c) ++ a = a ++ b ++ c ++ a := rewrite repeatedly List.appendAssoc
