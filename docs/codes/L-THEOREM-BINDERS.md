# L-THEOREM-BINDERS: A theorem's `∀` variables written after the colon

A warning: a theorem's leading `∀` variables belong before the colon, `theorem t ∀ (n: Nat): P`, not `theorem t: ∀ (n: Nat) => P`. `lint --fix=theorem-binders` moves them there; the statement is unchanged, so a definition's hash without proofs stays the same.
