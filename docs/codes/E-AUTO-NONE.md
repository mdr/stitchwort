# E-AUTO-NONE: An auto argument no procedure decides

An `auto` argument asks the compiler to prove the statement by deciding it. This statement is about every `Nat`, which nothing decides.

```sw broken
def impossible: [auto ok: ∀ (n: Nat) => n = 0] → Nat := 0

def use: Nat := impossible
```

```sw fixed
def impossible: [auto ok: 1 = 1] → Nat := 0

def use: Nat := impossible
```
