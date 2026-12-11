# L-TO-SET: A list built into a set or map by the library's constructor

A warning: `Set.fromList xs` and `Map.fromList xs`, where `xs` isn't a list literal, are the methods `xs.toSet` and `xs.toMap`, which the library defines by those constructors. `lint --fix=to-set` writes the method form, or `.toSet` after a pipe; the result is definitionally equal, but it is a new term, so the hashes of the edited declarations and of those mentioning them may move. The hint shows the rewrite written with the code's own names and expressions.

```sw broken
import Std (List, Nat, Set)

def distinct (numbers: List Nat): Set Nat := Set.fromList numbers
```

```sw fixed
import Std (List, Nat, Set)

def distinct (numbers: List Nat): Set Nat := numbers.toSet
```
