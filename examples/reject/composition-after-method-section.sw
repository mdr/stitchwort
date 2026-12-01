-- expect-error: E-UNKNOWN-FIELD
-- A method section stops before `∘`: `(.scale ∘ double)` is
-- `(r => r.scale) ∘ double`, which gives `double` a `Rule`, not
-- `r => r.scale ∘ double`. With a field that is itself a function, write
-- that lambda.

type Rule = { scale: Nat → Nat }

def double (n: Nat): Nat := n * 2

def scaled (rules: List Rule): List (Nat → Nat) := rules.map (.scale ∘ double)
