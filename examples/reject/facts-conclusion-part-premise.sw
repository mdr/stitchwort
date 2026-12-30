-- expect-error: E-FACTS
-- A rule that concludes the goal as one side of an `∧`, whose premise nothing
-- proves (SW-4524): the note names the rule.

theorem noPremise ∀ (p q r: Prop) (mk: r → p ∧ q): p := byFacts
