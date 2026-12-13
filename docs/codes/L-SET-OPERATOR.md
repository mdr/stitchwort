# L-SET-OPERATOR: A set union or intersection written as a call

A hint: `a.union b` or `Set.union a b` on sets is `a ∪ b`, and `a.intersect b` or `Set.intersect a b` is `a ∩ b`. The symbols are the same term as the library calls (D3931), so `lint --fix=set-operator` keeps every hash. Not a `Map`'s or a `List`'s call, which have no `∪`, not where nothing says a `Set` is expected, and not in the library files that come before the `Union` and `Intersect` instances of `Set` (`Set/Operators.sw`'s laws, `Set/Spec.sw`), where `∪` has nothing to go through.  It stays quiet where the rewrite would be circular or not defined yet: in the definition of the `∪` and `∩` instances itself, in a declaration it is built on, and in the library files and the core loaded before it (the hint names a library definition, which there is not available to write; SW-6839).

```sw broken
import Std (Nat, Set)

def both (a b: Set Nat): Set Nat := a.union b
```

```sw fixed
import Std (Nat, Set)

def both (a b: Set Nat): Set Nat := a ∪ b
```
