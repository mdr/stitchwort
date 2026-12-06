# E-VEC-LITERAL: An item a `Vec` literal can't have

Where a `Vec a n` is expected, brackets build one from items and at most one final spread of another `Vec`: `[x, y, ..v]`. A `Vec`'s length is in its type, so items whose number depends on a value are refused: a guarded item `if c => x` and a `for` item. A spread must be a `Vec` (for a list, `Vec.fromList xs` has length `xs.length`), and for now it must come last. Build a `List` and convert it, give a guarded item both cases with `if c then x else y`, or map over a vector with `v.map f`.

```sw broken
import Std (Vec)

def maybe (c: Bool): Vec Nat 1 := [if c => 1]
```

```sw fixed
import Std (Vec)

def maybe (c: Bool): Vec Nat 1 := [if c then 1 else 0]
```
