# L-REWRITE-UNUSED: A rule of `rewrite repeatedly` that applies nowhere

A warning: one of the written rules rewrote nothing in any of the goal's cases, so it is doing no work. Remove it from the list. (A rule that is itself the hypothesis the goal closes by, where no rule applied, gets no warning.) There is no fix: which rules a proof leans on is the author's call, and a rule may be kept deliberately for the shape it enforces.

```sw broken
import Std (List, Nat)

theorem unused ∀ (xs: List Nat): xs ++ [] = xs :=
  rewrite repeatedly [List.appendNil, List.reverseCons]
```

```sw fixed
import Std (List, Nat)

theorem unused ∀ (xs: List Nat): xs ++ [] = xs :=
  rewrite repeatedly [List.appendNil]
```
