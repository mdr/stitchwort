# E-READING-PLACE: A reading declared away from its test's function

A reading is filed where its test's function is (the same namespace in a project, the same file in the library), so that it is there whenever the test is. A `@[reading]` theorem about a function declared elsewhere, such as the library's `Nat.leq`, is refused, and the theorem can still be used by name without the attribute. Declare the function yourself, or leave the library's alone.

```sw broken
import Std (Bool, Nat, Iff)

@[reading]
theorem leqReads (m n: Nat): Nat.leq m n ↔ m ≤ n := { forward = h => h, backward = h => h }
```

```sw fixed
import Std (Bool, Nat, Iff)

theorem leqReads (m n: Nat): Nat.leq m n ↔ m ≤ n := { forward = h => h, backward = h => h }
```
