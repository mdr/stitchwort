-- Without the brackets, `repeatedly` is reported as an unknown name; nothing
-- says that the rules go in brackets.
import Std (List)

theorem three ∀ (a b c: List Nat): ((a ++ b) ++ c) ++ a = a ++ b ++ c ++ a := rewrite repeatedly List.appendAssoc
