# L-SPEC-SHAPE: A theorem named like a spec whose statement doesn't fit

A warning: the theorem is named `fSpec` for a function `f` with effects, which a `let` running `f` uses for a fact, but its statement isn't `Effect.Always P (f …)` (or `Effect.AlwaysIn`), so no `let` will use it. Without this warning the `let` simply gets no fact, and the first sign is an unrelated `E-AUTO-STUCK` later. Rename the theorem or restate it. There is no fix: which of the two is meant is the author's call.

```sw broken
import Std (Fail, List, Option, Effect)

def lastOf (xs: List Nat): {Fail} Nat := xs.last.orFail "empty"

def firstOf (xs: List Nat): {Fail} Nat := xs.head.orFail "empty"

theorem lastOfSpec ∀ (xs: List Nat): Effect.Always (x => xs.head = Some x) (firstOf xs) :=
  Option.orFailSpec xs.head "empty"
```

```sw fixed
import Std (Fail, List, Option, Effect)

def lastOf (xs: List Nat): {Fail} Nat := xs.last.orFail "empty"

def firstOf (xs: List Nat): {Fail} Nat := xs.head.orFail "empty"

theorem firstOfSpec ∀ (xs: List Nat): Effect.Always (x => xs.head = Some x) (firstOf xs) :=
  Option.orFailSpec xs.head "empty"
```
