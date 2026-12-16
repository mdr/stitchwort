# L-OR-FAIL: A `match` that is `.orFail`

A hint: a `match` on an `Option` with the arms `Some x => x` and `None => Fail.fail msg` is `o.orFail msg`, and one on a `Result` with `Ok x => x` and `Err e => Fail.fail e` is `r.orFail`. The library defines `Option.orFail` and `Result.orFail` by exactly those arms. `lint --fix=or-fail` writes the call after the subject (a call or a pipe as the subject is piped, `xs |> .nonEmpty |> .orFail "…"`; a subject that binds more loosely goes in brackets). The new term is `Option.orFail o msg`, a call that unfolds to the `match`, so the fix is convertible, not the same term: hashes move through the edited declarations, and the fix is applied only where the trial confirms the two bodies agree. The hint shows the rewrite written with the code's own names and expressions.  It stays quiet where the rewrite would be circular or not defined yet: in the definition of `.orFail` itself, in a declaration it is built on, and in the library files and the core loaded before it (the hint names a library definition, which there is not available to write; SW-6839). It is quiet on a definition's whole body too: the call would replace the arms its equations and proofs case on (the rule `L-MATCH-SOME` has; SW-6813).

```sw broken
import Std (Fail, Nat, Option)

def head (o: Option Nat): {Fail} Nat :=
  let what := "missing"
  match o with
    | Some n => n
    | None => Fail.fail what
```

```sw fixed
import Std (Fail, Nat, Option)

def head (o: Option Nat): {Fail} Nat :=
  let what := "missing"
  o.orFail what
```

It stays quiet where the `match` is something else: a value arm that does more than return what it binds, another failing arm (a different call, an arm that does more), a guard, a wildcard in place of `None` or `Err e`, a `Fail.fail` that is not the library's, several subjects, and, for a `Result`, `Err _ => Fail.fail msg` or any message but the error itself (`Result.orFail` fails with the error).
