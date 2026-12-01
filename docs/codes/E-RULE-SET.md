# E-RULE-SET: A rule set with no rules to use

A set's rules are fixed where it is declared, as a `rewrite repeatedly` checks its rules: a set defined in terms of itself, or of a set that names it back, has no rules to start from, and the message names the cycle. A set also holds names only — a lemma applied to arguments, or a hypothesis, goes in the `rewrite repeatedly` itself. Break the cycle by listing a rule directly instead of through the set.

```sw broken
rules foo := [foo]
```

```sw fixed
import Std (List)

rules mine := [List.appendNil]
```
