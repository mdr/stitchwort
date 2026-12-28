-- `thunk.eta` is for the standard library: a message names the theorem marked by
-- it for any program (docs/syntax.md, "Attributes").
-- expect-error: E-ATTRIBUTE
import Std (Function, Nat)

@[thunk.eta]
theorem runs ∀ (run: () → Nat): (() => run ()) = run := Function.thunkEta run
