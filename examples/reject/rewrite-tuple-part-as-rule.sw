-- expect-error: E-REWRITE-RULE
-- After a `rewrite` the comma starts another rule, not the pair's second
-- part: the error says to put the `rewrite` in brackets of its own.
theorem bad ∀ (a b: Nat) (fact: a = b): a + 1 = b + 1 ∧ Unit := (rewrite fact, ())
