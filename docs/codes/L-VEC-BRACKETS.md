# L-VEC-BRACKETS: A `Vec` built or matched with its constructors

A hint: `VCons x xs`, `VNil` and `Vec.append u v`, built or matched where a `Vec` is already expected, are the list literals `[x, ..xs]`, `[]` and `[..u, ..v]`; a chain `VCons a (VCons b VNil)` is `[a, b]`. The brackets are the same term, so `lint --fix=vec-brackets` keeps every hash. Not where nothing says a `Vec` is expected, since there `[x]` builds a `List`, nor `VCons` used as a function or one that names its length, `[n := k]`.  The hint for `Vec.append u v` as `[..u, ..v]` stays quiet inside the definition of `Vec.append` itself and where it is not declared yet (SW-6839); so does the hint for a `VCons` chain that ends in a `Vec.append u v` there, whose literal would write that call as a spread (SW-6860).

```sw broken
import Std (Nat, Vec)

def single (x: Nat): Vec Nat 1 := VCons x VNil
```

```sw fixed
import Std (Nat, Vec)

def single (x: Nat): Vec Nat 1 := [x]
```
