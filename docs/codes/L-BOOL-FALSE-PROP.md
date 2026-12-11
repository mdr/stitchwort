# L-BOOL-FALSE-PROP: `False` or `True` written as a proposition

A hint: `False` and `True` are the `Bool`'s values. Where a proposition is expected, as the result of a theorem or a side of `→`, `∧` or `∨`, a `Bool` is read as the equation `b = True`, so `theorem t (n: Nat) (h: n < 0): False` states `False = True`, not that the hypotheses are contradictory. The empty proposition is `Void`, and the trivially true one is `Unit`. A hole whose goal is `False = True` notes the same thing; this hint says it at the statement. `lint --fix=bool-false-prop` writes `Void` for `False` and `Unit` for `True`; the statement's term changes, so the fix applies only when asked for by name (the editor offers it in a theorem's statement), and where the check afterwards is clean.

```sw broken
import Std (Nat)

theorem noNegative ∀ (n: Nat) (h: n < 0): False := arithmetic
```

```sw fixed
import Std (Nat)

theorem noNegative ∀ (n: Nat) (h: n < 0): Void := arithmetic
```

It stays quiet where the `Bool` is meant: a side of an `=` (`b = False`), a `Bool` definition's body or argument, an `if` that gives the two literals, and a `test`. `@[allow "bool-false-prop"]` silences it where a statement really is the equation `False = True`.
