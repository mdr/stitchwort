# L-BOUNDED-FORALL: A quantifier with its bound written as a premise

A hint: `∀ (x: T) => x ∈ c → P` is `∀ (x ∈ c) => P`, and `∃ (x: T) => x ∈ c ∧ P` is `∃ (x ∈ c) => P`, when the premise follows its variable, `c` doesn't mention the variable, and the proof of the premise isn't used. The bounded form is the same term and reads as the set it quantifies over. `lint --fix=bounded-forall` rewrites it, keeping the variable's type only where it isn't the one `c`'s elements have (`∀ ((x: T) ∈ c)`).

```sw broken
import Std (List, Nat)

def every (xs: List Nat): Prop := ∀ (x: Nat) => x ∈ xs → x = x
```

```sw fixed
import Std (List, Nat)

def every (xs: List Nat): Prop := ∀ (x ∈ xs) => x = x
```
