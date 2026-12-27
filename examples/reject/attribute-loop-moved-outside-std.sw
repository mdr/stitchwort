-- expect-error: E-ATTRIBUTE
-- `@[loop.moved]` marks an equation that the compiler moves a loop by, before it
-- tries a law about loops again. Only the standard library uses it.
import Std (Nat, byComputing)

@[loop.moved]
theorem same ∀ (n: Nat): n = n := byComputing
