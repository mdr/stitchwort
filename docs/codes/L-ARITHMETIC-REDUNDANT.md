# L-ARITHMETIC-REDUNDANT: An item of `arithmetic [...]` that `arithmetic` reads from scope

A hint: `arithmetic` reads every hypothesis in scope (parameters, `let`s, the condition of an `if`, a match equation in a `decreasing` definition), so listing one of them as `arithmetic [h]` adds nothing. The check is exact: where an item is a plain name in scope, the checker runs the tactic again without it, and the hint fires only if the goal is still proved. It drops all the plain names at once; if that fails and there are at most three, it drops them one at a time, on top of those already dropped, so that the flagged items can all go together. An item that is an expression or an applied lemma (`h n`, `lemma x`) isn't a candidate: `arithmetic` can't build it from scope.

The quick fix drops the flagged items; a list left empty goes with its brackets, leaving plain `arithmetic`. Only the proof changes, not any statement. The hint stays quiet on the `h` of an `if h:` that [L-IF-NAME-UNUSED](L-IF-NAME-UNUSED.md) flags, since that fix drops the name and its list items itself.

```sw broken
import Std (Nat)

theorem fromParameter ∀ (a b: Nat) (ordered: a < b): a ≤ b := arithmetic [ordered]
```

```sw fixed
import Std (Nat)

theorem fromParameter ∀ (a b: Nat) (ordered: a < b): a ≤ b := arithmetic
```
