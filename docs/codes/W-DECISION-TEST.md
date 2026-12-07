# W-DECISION-TEST: A `Decidable` instance that doesn't decide with the reading's test

An instance `Decidable P` decides a proposition `P` with a `Bool` test other than the one an `@[reading]` theorem says reads `P`. Then `if P` and `if test` are two different tests, so `rewrite` and `match h:` don't treat them alike. Write the decision with the reading's test, `holds = test`, and take its proofs from the reading.

```sw broken
import Std (Bool, Nat)

def Small (n: Nat): Prop := n < 10

def isSmall (n: Nat): Bool := Nat.leq (Succ n) 10

@[reading]
theorem isSmallReads ∀ (n: Nat): isSmall n ↔ Small n := { forward = h => h, backward = h => h }

def smallTest (n: Nat): Bool := Nat.leq (Succ n) 10

instance decSmall (n: Nat): Decidable (Small n) := { holds = smallTest n, sound = h => h, complete = h => h }
```

```sw fixed
import Std (Bool, Nat)

def Small (n: Nat): Prop := n < 10

def isSmall (n: Nat): Bool := Nat.leq (Succ n) 10

@[reading]
theorem isSmallReads ∀ (n: Nat): isSmall n ↔ Small n := { forward = h => h, backward = h => h }

instance decSmall (n: Nat): Decidable (Small n) :=
  { holds = isSmall n, sound = (isSmallReads n).forward, complete = (isSmallReads n).backward }
```
