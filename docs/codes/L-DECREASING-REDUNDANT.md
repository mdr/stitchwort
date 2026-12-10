# L-DECREASING-REDUNDANT: A `[decreasing := proof]` the checker proves itself

A hint: a recursive call of a `decreasing` definition gives its proof as `[decreasing := proof]`, but `auto` proves the same decrease from the guard or the facts in scope, so the annotation can go. The check runs `auto`'s own search once more on the call's goal, with its usual step budget, and says nothing if that runs out or the goal still has an unknown in it. There is no quick fix: the proof `auto` finds is another term than the one written, so dropping the annotation changes the definition's hash.

```sw broken
import Std (Nat)

def halvings (n: Nat) (count: Nat): Nat
    decreasing n
:=
  let next := n / 2
  if guard: next < n then halvings next (count + 1) [decreasing := guard] else count
```

```sw fixed
import Std (Nat)

def halvings (n: Nat) (count: Nat): Nat
    decreasing n
:=
  let next := n / 2
  if guard: next < n then halvings next (count + 1) else count
```
