# L-FOLD: A recursive definition that is a fold

A hint: a definition over a list by two arms, `[]` and `[x, ..xs]`, that only threads an accumulator through a tail call, `| [] => acc | [x, ..xs] => f (step acc x) xs`, its other parameters passed on unchanged, is `xs.foldLeft acc step`; one that applies a step to each element and the rest's result, `| [] => z | [x, ..xs] => step x (f xs)`, is `xs.foldRight z step`. The list may be in any column, or matched by a body `match xs with`. Where a simpler function says it, the hint names that instead of `foldRight`: `| [] => [] | [x, ..xs] => [e x, ..f xs]` is `xs.map (x => e x)`, `| [] => [] | [x, ..xs] => g x ++ f xs` is `xs.flatMap g`, `| [] => 0 | [x, ..xs] => e x + f xs` is `xs.sumBy (x => e x)`, and `| [] => 0 | [_, ..xs] => 1 + f xs` (or `Succ (f xs)`) is `xs.length`. Where `filter`, `all` or `any` says it, prefer that too. Not a theorem, a definition whose result is a `Prop` or depends on a parameter, one with `decreasing`, one with a second recursive call or a step that sees the rest of the list, a member of a mutual group (its step calls back into the group, which a fold's lambda can't do structurally), nor a right fold whose call is under an `if`, a `match`, a lambda, a `let` or `&&`/`||` (the fold would compute what the definition skips), or whose result performs abilities (`foldRight` runs them last element first).

There is no fix: the definition becomes another term, a call of `List.foldLeft` or `List.foldRight`, so proofs that use its equations (`f.eq1`, `f.eq2`, `match induct`) or compute it need restating with the fold's lemmas. A definition kept recursive for its proofs can stay as it is, with `@[allow "fold"]`, and a reason.

Two caveats for definitions that proofs compute through:

- std's `List.foldRight` doesn't reduce on a cons (SW-6449 is looking at this), so a proof that computes `f [x, ..xs]` one step, which the recursive definition allows, may not go through the fold.
- `List.flatMap` brackets `a ++ b ++ rest` as `(a ++ b) ++ rest`, where the recursive definition has `a ++ (b ++ rest)`: a proof that computes through the definition and sees the one bracketing can't see the other.

When proofs compute through the definition, keep it with `@[allow "fold"]` and say why in the reason.

The hint is not given for a definition in a mutual group, and a group is found by the names a body mentions: a call `x.blank` counts as a call of every definition called `….blank`, so a list recursion calling a method that some other `….blank` method of the namespace reaches back through (`blankArms` in `tools/fmt`'s `Fmt/Blank.sw`, whose `first.blank` could be any of the namespace's `blank`s) is taken as part of that group, and isn't reported.

```sw broken
import Std (List, Nat)

def total (acc: Nat): List Nat → Nat
  | [] => acc
  | [x, ..rest] => total (acc + x) rest
```

```sw fixed
import Std (List, Nat)

def total (acc: Nat) (xs: List Nat): Nat := xs.foldLeft acc (sum x => sum + x)
```
