# L-FOLD: A recursive definition that is a fold

A hint: a definition over a list by two arms, `[]` and `[x, ..xs]`, that only threads an accumulator through a tail call, `| [] => acc | [x, ..xs] => f (step acc x) xs`, its other parameters passed on unchanged, is `xs.foldLeft acc step`; one that applies a step to each element and the rest's result, `| [] => z | [x, ..xs] => step x (f xs)`, is `xs.foldRight z step`. The list may be in any column, or matched by a body `match xs with`. Where `map`, `filter`, `sumBy`, `all` or `any` says it, prefer that. Not a theorem, a definition whose result is a `Prop` or depends on a parameter, one with `decreasing`, one with a second recursive call or a step that sees the rest of the list, a member of a mutual group (its step calls back into the group, which a fold's lambda can't do structurally), nor a right fold whose call is under an `if`, a `match`, a lambda, a `let` or `&&`/`||` (the fold would compute what the definition skips), or whose result performs abilities (`foldRight` runs them last element first).

There is no fix: the definition becomes another term, a call of `List.foldLeft` or `List.foldRight`, so proofs that use its equations (`f.eq1`, `f.eq2`, `match induct`) or compute it need restating with the fold's lemmas. A definition kept recursive for its proofs can stay as it is, with `@[allow "fold"]`.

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
