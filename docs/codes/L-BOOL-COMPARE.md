# L-BOOL-COMPARE: A `Bool` compared with `True` or `False`

A warning: `b == True` is `b`, `b == False` is `!b`, and an `if` on a `Bool` that gives the two literals is the condition or its negation, so the comparison says nothing the `Bool` doesn't. `Bool.beqTrue`, `Bool.beqFalse`, `Bool.ifTrueElseFalse` and `Bool.ifFalseElseTrue` prove the two equal, and `lint --fix=bool-compare` writes the plain form, whose result is worth checking. The hint shows the rewrite written with the code's own names and expressions.

```sw broken
import Std (Bool)

def same (b: Bool): Bool := b == True
```

```sw fixed
import Std (Bool)

def same (b: Bool): Bool := b
```
