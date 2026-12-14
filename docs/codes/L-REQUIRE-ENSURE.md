# L-REQUIRE-ENSURE: A `Fail.require` whose proof is never named

A hint: `let { proof = h } := Fail.require c msg` names the proof `c = True` for the lines below. But `Fail.ensure c msg` as a line gives them the same fact unnamed (the spec `Fail.ensureSpec`, effectful-let-facts.md §4), and an `[auto]` argument, `arithmetic` or an omitted proof field finds it there. So `Fail.ensure` is enough where the rest never writes `h`.

The hint fires only when the rewritten program checks: the checker elaborates `Fail.ensure c msg` followed by the rest against the same goal, and undoes it, and the hint is given only if that succeeds. So it stays quiet where the rest writes `h` at all (as an argument `[p := h]` or a field's value), and where the rewritten form doesn't check. There is no quick fix: the term changes.

```sw broken
import Std (Fail, Nat)

def safeDiv (n d: Nat) [auto nonzero: (d != 0) = True]: Nat := n / d

def divided (n d: Nat): {Fail} Nat :=
  let { proof = _ } := Fail.require (d != 0) "zero divisor"
  safeDiv n d
```

```sw fixed
import Std (Fail, Nat)

def safeDiv (n d: Nat) [auto nonzero: (d != 0) = True]: Nat := n / d

def divided (n d: Nat): {Fail} Nat :=
  Fail.ensure (d != 0) "zero divisor"
  safeDiv n d
```
