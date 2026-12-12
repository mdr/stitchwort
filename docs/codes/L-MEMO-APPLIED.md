# L-MEMO-APPLIED: A memoised function applied at once

A hint: `Function.memoiseOn keys f x`, `Function.memoiseBelow n f x` and `Function.memoise f x`, the library's, given every argument in one call (or the last one piped in: `x |> Function.memoiseOn keys f`), build the table afresh each time. That computes `f` at every key and then looks one up, so it is slower than calling `f` (measured: 5.22 s against 0.70 s plain on native, 102 s against 7.9 s on the machine). The saving comes from sharing one memoised function between calls.

Bind it once, in a `let` outside the loop or function or as a top-level `def`, and call that. There is no quick fix: where to hoist it depends on the code.

The hint stays silent for a memoised function that is bound, passed on or only partly applied, and in a theorem or a `Prop`-valued definition. Allow it with `@[allow "memo-applied"]` where the form is on purpose.

```sw broken
import Std (Function, Nat)

def square (n: Nat): Nat := Function.memoiseBelow 100 (k => k * k) n
```

```sw fixed
import Std (Function, Nat)

def square: Nat → Nat := Function.memoiseBelow 100 (k => k * k)
```
