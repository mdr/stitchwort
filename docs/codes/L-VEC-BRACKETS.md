# L-VEC-BRACKETS: A `Vec` built or matched with its constructors

A hint: `VCons x xs`, `VNil` and `Vec.append u v`, built or matched where a `Vec` is already expected, are the list literals `[x, ..xs]`, `[]` and `[..u, ..v]`; a chain `VCons a (VCons b VNil)` is `[a, b]`. The brackets are the same term, so `lint --fix=vec-brackets` keeps every hash. Not where nothing says a `Vec` is expected, since there `[x]` builds a `List`, nor `VCons` used as a function or one that names its length, `[n := k]`.

```sw broken
import Std (Nat, Vec)

def single (x: Nat): Vec Nat 1 := VCons x VNil
```

```sw fixed
import Std (Nat, Vec)

def single (x: Nat): Vec Nat 1 := [x]
```
