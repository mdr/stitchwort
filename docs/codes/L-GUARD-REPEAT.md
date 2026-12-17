# L-GUARD-REPEAT: A guard that compares two names the pattern binds

A hint: an arm's guard begins with `a = b`, where `a` and `b` are both variables this arm's own patterns bind, as in `| (a, b) if a = b => …`. Writing the name twice, `| (a, a) => …`, asks for the same thing: the compiler turns the second `a` into a hidden name and puts the equation at the front of the arm's condition. It covers `match` arms, a definition's arms and clause lambdas. `lint --fix=guard-repeat` writes `a` where `b` was and takes `a = b` out of the guard (the `if` goes too when that was all of it); for the plain shape the term is the same, so no hash moves.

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

Two shapes get a fix that is the same function but not the same term, so it is class "proved equal": `lint --fix=guard-repeat` applies it when asked by name, and the editor offers it to check.

- A `b` the rest of the guard or the body still uses: the fix writes `a` for those uses too. `| (a, b) if a = b => a + b` becomes `| (a, a) => a + a`. The arm then reads `a` where it read `b`, which the guard said were equal but isn't the same term. The hint's range runs to the end of the arm. It stays quiet where the rename would be spoiled: a use of `b` inside a binder of `a` (a lambda `fun a => a + b`, a `let a`, a `match` arm binding `a`) would be captured, and a punned field `{ b }` would change the field's name.
- A guard written `b = a` with `b` bound second: `| (a, b) if b = a => 1` becomes `| (a, a) => 1`. A repeated name puts `a = b` in the guard, so this is that equation turned round: the same function by symmetry of equality, but a different term, so it has the same class and fix, not no fix at all.

It stays quiet where the rewrite wouldn't read the same: `a == b` (a `Bool` test, another term), a named guard `if h:`, an arm that repeats a name already, names bound outside the arm or inside an or-pattern, a punned record field, and a `b` whose rename would be captured (above).

The same hint fires on an arm with no guard whose body is `if a == b then A else B`, for two variables the arm's patterns bind, `A` not using the later one: an arm `| (a, a) => A` before it, keeping `else B` in this one, says the same. There is no fix: `==` is a `Bool` test and the repeated name is the type's `=`, so the term would change. It stays quiet where a side is bound outside the arm, a field or a constant (`n == b`, `a == p.fst`, `a == 0`), and for `if a == b && … then`, whose else branch also covers a failed second test.
