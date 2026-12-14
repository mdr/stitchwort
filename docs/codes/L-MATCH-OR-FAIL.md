# L-MATCH-OR-FAIL: A named `match` that is `let x := o.orFail msg`

A hint: `match h: o with | None => Fail.fail msg | Some x => rest`, in either arm order, names the equation `h: o = Some x` for the lines below. But `let x := o.orFail msg` gives those lines the same fact unnamed (the spec `Option.orFailSpec`, effectful-let-facts.md §4), and an `[auto]` argument, `arithmetic` or an omitted proof field finds it there. So the name goes where the rest never writes it.

The hint fires only when the rewritten program checks: the checker elaborates `let x := o.orFail msg` and `rest` against the same goal, and undoes it, and the hint is given only if that succeeds. So it stays quiet where the rest writes `h` at all, as an argument (`headed xs first [isHead := h]`) or as a record field's value (`{ items = xs, first, isHead = h }`): the hint never asks for a proof the program gives by name to be left out. It also stays quiet on a `Result` (`Result.orFail` fails with the error itself, which `Err e => Fail.fail e` is, and the lint `or-fail` covers that), on an unnamed scrutinee, a guard, an arm that fails another way, and where the rewritten form doesn't check (a goal that mentions `o` and needed the match to refine it, say). There is no quick fix: the term changes.

```sw broken
import Std (Fail, List, Option)

type Headed = { items: List Nat, first: Nat, isHead: items.head = Some first }

def headed (xs: List Nat) (first: Nat) [auto isHead: xs.head = Some first]: Headed :=
  { items = xs, first = first, isHead = isHead }

def lead (xs: List Nat): {Fail} Headed := match h: xs.head with
  | None => Fail.fail "empty"
  | Some first => headed xs first
```

```sw fixed
import Std (Fail, List, Option)

type Headed = { items: List Nat, first: Nat, isHead: items.head = Some first }

def headed (xs: List Nat) (first: Nat) [auto isHead: xs.head = Some first]: Headed :=
  { items = xs, first = first, isHead = isHead }

def lead (xs: List Nat): {Fail} Headed :=
  let first := xs.head.orFail "empty"
  headed xs first
```
