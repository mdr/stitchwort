# L-SUBSET: A subset written as a quantifier

A hint: `∀ (x ∈ a) => x ∈ b` is `a ⊆ b`, when the binder's body is exactly the variable's membership in another collection, the variable is written nowhere else, and both sides are collections `∈` takes (a list, a non-empty list, a set, a map's keys, a bag or a bimap's keys). The two are the same term (D3930, docs/proposals/set-operators.md §2 P): `a ⊆ b` builds the bounded binder, and the goal printer shows a statement that way too, so the fix keeps every hash.

```sw broken
import Std (List, Nat)

def each (xs ys: List Nat): Prop := ∀ (x ∈ xs) => x ∈ ys
```

```sw fixed
import Std (List, Nat)

def each (xs ys: List Nat): Prop := xs ⊆ ys
```

It stays quiet where the statement is something else: a body that is more than that membership (`∀ (x ∈ xs) => x ∈ ys → x = x`), a variable written in the other collection (`∀ (x ∈ xs) => x ∈ [x]`), a binder written with a type (`∀ (x: T) => x ∈ a → x ∈ b`, which `L-BOUNDED-FORALL` folds first), and a binder after another of the same `∀` (`∀ (n: Nat) (x ∈ a) => x ∈ b`), which the fix would have to keep.
