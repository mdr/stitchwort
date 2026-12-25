# L-IF-NAME-UNUSED: An `if h:` whose name the branches don't need

A hint: in `if h: cond then … else …` the name `h` is for the proof of the condition, but the bare `if cond then … else …` already has the condition for the branches, unnamed, and `arithmetic`, `byFacts`, `cases` and `auto` read every fact in scope, named or not. So `h` can go where neither branch mentions it, or where it only appears as an item of an `arithmetic [...]` list. `lint --fix=if-name-unused` drops `h:` and each listed `h` (a list left empty goes with its brackets, leaving `arithmetic`). The hint underlines the `h:`, on an `if` line of a block as on the nested form. The proofs change, so the fix is applied only when asked for by name, and only where the check afterwards is clean.

The hint stays quiet where `h` is used any other way (as an argument, in a `rewrite`, a `match`, or `cases h`), and where a branch still has a `?`, whose proof may yet want the name.

It also stays quiet where the bare `if` wouldn't do. In a definition (not in a theorem or a `decreasing` one), a condition the checker reads as a `Bool`, such as `a < b ∨ b < a`, `a == b` or `isSmall n`, gives its branches the fact only when a proof in them fails without it: an `auto` (or an `[auto]` argument, or a proof field left out) or an `arithmetic`. `byFacts` and `cases` don't ask for it, so `if h:` stays where one of them reads the condition. The checker tries the bare `if` there, and the hint is given only if it checks.

The hint also stays quiet in a `decreasing` definition where the elaborated branches use `h` though the source doesn't, as when a recursive call's termination proof reads it (`if h: n < 2 then 0 else half (n - 2) + 1`): the bare `if` would bind that proof unnamed, which gives the definition a `%plain` form and states its `unfold` with it, so the fix would change the definition's hash and the goals that unfold it. A use as an argument that `auto` could fill (`f x h`) is not looked at.

```sw broken
import Std (Nat)

def gap (a b: Nat): Nat :=
  if h: a < b then
    let ordered: a ≤ b := arithmetic [h]
    b - a
  else 0
```

```sw fixed
import Std (Nat)

def gap (a b: Nat): Nat :=
  if a < b then
    let ordered: a ≤ b := arithmetic
    b - a
  else 0
```
