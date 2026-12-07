# L-GUARD-REPEAT: A guard that compares two names the pattern binds

A hint: an arm's guard begins with `a = b`, where `a` and `b` are both variables this arm's own patterns bind, as in `| (a, b) if a = b => …`. Writing the name twice, `| (a, a) => …`, asks for the same thing: the compiler turns the second `a` into a hidden name and puts the equation at the front of the arm's condition. It covers `match` arms, a definition's arms and clause lambdas. `lint --fix=guard-repeat` writes `a` where `b` was and takes `a = b` out of the guard (the `if` goes too when that was all of it); the term is the same, so no hash moves.

```sw broken
import Std (Nat, Pair)

def same (p: Pair Nat Nat): Nat := match p with
  | (a, b) if a = b => a
  | _ => 0
```

```sw fixed
import Std (Nat, Pair)

def same (p: Pair Nat Nat): Nat := match p with
  | (a, a) => a
  | _ => 0
```

It stays quiet where the rewrite wouldn't read the same: `a == b` (a `Bool` test, another term), `b = a` with `b` bound first (the equation would turn round), a named guard `if h:`, an arm that repeats a name already, names bound outside the arm or inside an or-pattern, a punned record field, and a `b` that the rest of the guard or the body still uses (it would have no binder left).

The same hint fires on an arm with no guard whose body is `if a == b then A else B`, for two variables the arm's patterns bind, `A` not using the later one: an arm `| (a, a) => A` before it, keeping `else B` in this one, says the same. There is no fix: `==` is a `Bool` test and the repeated name is the type's `=`, so the term would change. It stays quiet where a side is bound outside the arm, a field or a constant (`n == b`, `a == p.fst`, `a == 0`), and for `if a == b && … then`, whose else branch also covers a failed second test.
