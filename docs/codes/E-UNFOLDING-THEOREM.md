# E-UNFOLDING-THEOREM: An unfolding list names a theorem

Every theorem is sealed: no other declaration sees its proof, only its statement, so one can't be named in `unfolding`.

```sw broken
import Std (Nat)

theorem addZero ∀ (n: Nat): n + 0 = n := byComputing

def cast (n x: Nat): Nat := J (y p => Nat) x (addZero n)

theorem castComputes: cast 3 5 = 5 unfolding addZero := byComputing
```

```sw fixed
import Std (Nat)

theorem addZero ∀ (n: Nat): n + 0 = n := byComputing

def cast (n x: Nat): Nat := J (y p => Nat) x (addZero n)

theorem castComputes: cast 3 5 = 5 := byComputing
```
