-- `moved.pure` is for the standard library: a message names the theorem marked
-- by it for any program (docs/syntax.md, "Attributes").
-- expect-error: E-ATTRIBUTE
import Std (Nat)

@[moved.pure]
theorem same ∀ (n: Nat): n = n := byComputing
