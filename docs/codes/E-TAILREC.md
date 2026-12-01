# E-TAILREC: A @[tailrec] definition that isn't tail recursive

`@[tailrec]` promises the definition runs in constant stack, so each recursive call must be the last thing done. Here the call decides an `if`.

```sw broken
import Std (Nat)

@[tailrec]
def f: Nat → Nat
  | 0 => 0
  | Succ n => if f n == 0 then 1 else 2
```

```sw fixed
import Std (Nat)

@[tailrec]
def f: Nat → Nat
  | 0 => 0
  | Succ n => f n
```
