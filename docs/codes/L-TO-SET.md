# L-TO-SET: A list built into a set or map by the library's constructor

A warning: `Set.fromList xs` and `Map.fromList xs`, where `xs` isn't a list literal, are the methods `xs.toSet` and `xs.toMap`, which the library defines by those constructors. `lint --fix=to-set` writes the method form, or `.toSet` after a pipe; the result is definitionally equal, but it is a new term, so the hashes of the edited declarations and of those mentioning them may move. The hint shows the rewrite written with the code's own names and expressions.  It stays quiet where the rewrite would be circular or not defined yet: in the definition of `.toSet` and `.toMap` itself, in a declaration it is built on, and in the library files and the core loaded before it (the hint names a library definition, which there is not available to write; SW-6839). It also stays quiet in a theorem and a `Prop`-valued definition, whose statement and proof say `Set.fromList` by name: the fix is a convertible term, not the same one, and `--fix` never applies such a fix to a statement.

```sw broken
import Std (List, Nat, Set)

def distinct (numbers: List Nat): Set Nat := Set.fromList numbers
```

```sw fixed
import Std (List, Nat, Set)

def distinct (numbers: List Nat): Set Nat := numbers.toSet
```
