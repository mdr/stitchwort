# L-ARITHMETIC-REDUNDANT: An item of `arithmetic [...]` that it doesn't need

A hint: `arithmetic` reads every hypothesis in scope (parameters, `let`s, the condition of an `if`, a match equation in a `decreasing` definition), so listing one of them as `arithmetic [h]` adds nothing. The check is exact: where an item is a plain name in scope, the checker runs the tactic again without it, and the hint fires only if the goal is still proved. It drops all the plain names at once; if that fails and there are at most three, it drops them one at a time, on top of those already dropped, so that the flagged items can all go together. 

A call of a lemma (`Nat.mulComm a b`, `spec.bounded`) isn't in scope, so it is a candidate only where the proof `arithmetic` found doesn't mention it. All such calls in the list are then dropped together, with the names above, in one more search, and flagged if the goal is still proved. An `arithmetic` checked several times (under `cases … then`) needs an item if any of the checks does.

An empty list, `arithmetic []`, is flagged as well: it is the same as `arithmetic`.

The quick fix drops the flagged items; a list left empty goes with its brackets, leaving plain `arithmetic`. Only the proof changes, not any statement. The hint stays quiet on the `h` of an `if h:` that [L-IF-NAME-UNUSED](L-IF-NAME-UNUSED.md) flags, since that fix drops the name and its list items itself.

```sw broken
import Std (Nat)

theorem fromParameter ∀ (a b: Nat) (ordered: a < b): a ≤ b := arithmetic [ordered]
```

```sw fixed
import Std (Nat)

theorem fromParameter ∀ (a b: Nat) (ordered: a < b): a ≤ b := arithmetic
```
