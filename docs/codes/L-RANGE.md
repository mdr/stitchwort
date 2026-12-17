# L-RANGE: A written `List.range` that is a range

A hint: a written `List.range a b` is the range `a ..< b`, and `List.range a (b + 1)` is `a ..= b`. The two are the same term, so `lint --fix=range` keeps every hash; it leaves alone a `List.range` as the right side of `in`, where `x in List.range a b` tests the list and `x in a ..< b` is the different `List.inRange`. The hint shows the rewrite written with the code's own names and expressions.

A written `List.rangeFrom (b - a) a` is the range `a ..< b` too: `List.range a b` unfolds to `List.rangeFrom (b - a) a`, so the two are convertible, but not the same term, and the fix's class is convertible: `lint --fix=range` moves the edited declaration's hash, and its trial refuses the fix where a proof that rewrites with the call breaks. It is flagged in a definition's body only, not in a statement or a proof, where the rewrite would change what is written. The count must be the end less the start, and the start the same expression as the one subtracted. Any other `List.rangeFrom count start` is not flagged: `start ..< start + count` is the same term only for literal numbers, and no fix could write it.

```sw broken
import Std (List, Nat)

def upto (n: Nat): List Nat := List.range 0 n
```

```sw fixed
import Std (List, Nat)

def upto (n: Nat): List Nat := 0 ..< n
```
