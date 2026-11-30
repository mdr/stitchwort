-- expect-error: E-RULE-SET
-- A set's rules are fixed where it is declared, so it can't hold itself.
rules foo := [foo]
