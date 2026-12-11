# L-RANGE: A written `List.range` that is a range

A hint: a written `List.range a b` is the range `a ..< b`, and `List.range a (b + 1)` is `a ..= b`. The two are the same term, so `lint --fix=range` keeps every hash; it leaves alone a `List.range` as the right side of `in`, where `x in List.range a b` tests the list and `x in a ..< b` is the different `List.inRange`. The hint shows the rewrite written with the code's own names and expressions.

A written `List.rangeFrom count start`, with the count first, is also said as `start ..< start + count`, which the hint quotes with the code's own names. That one has no fix: `List.range a b` is `List.rangeFrom (b - a) a`, so the range is `List.rangeFrom ((start + count) - start) start`, the same term only for literal numbers (by computing), not for variables. That hint is for program code only: it stays quiet in a theorem, in a definition whose type is a `Prop`, and inside proof terms (`calc`, `rewrite`, `arithmetic`, `cases`, `byWalking`, `byFacts`, `ring`), where a range would change the statement's term.

```sw broken
import Std (List, Nat)

def upto (n: Nat): List Nat := List.range 0 n
```

```sw fixed
import Std (List, Nat)

def upto (n: Nat): List Nat := 0 ..< n
```
