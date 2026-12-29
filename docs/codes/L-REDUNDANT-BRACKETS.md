# L-REDUNDANT-BRACKETS: Brackets round a single piece

A hint: an argument or operand that is one piece, a name, a literal, a proof that is one word (`arithmetic`, `algebra`, `cases`), or a list, record, tuple or bracketed form, needs no brackets of its own. `lint --fix=redundant-brackets` drops them, and every hash is kept: the two are the same term. Brackets round a call, a lambda, an operator expression, a negative numeral or a method section are not reported, nor are those of a head `(f) x`, a receiver `(x).f` or a list item, and not `(at)` in a `rewrite` rule, where `at` is reserved and the brackets keep it an argument. Nor are they round a one-word proof that would take what comes next as its own: `(arithmetic)` or `(algebra)` before a `[`, its list of facts, and `(cases)` before a `then`.

```sw broken
import Std (List, Nat)

def sum3 (a: Nat) (b: Nat) (c: Nat): Nat := a + b + c

def total (xs: List Nat): Nat := sum3 (xs.length) (2) (xs.length + 1)
```

```sw fixed
import Std (List, Nat)

def sum3 (a: Nat) (b: Nat) (c: Nat): Nat := a + b + c

def total (xs: List Nat): Nat := sum3 xs.length 2 (xs.length + 1)
```
