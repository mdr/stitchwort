-- expect-error: E-RULE-SET
-- Two sets whose rules name each other have no rules to start from.
rules a := [b]
rules b := [a]
