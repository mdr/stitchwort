# E-IMPLICIT-FIELD: An automatic implicit field depends on a written field

A constructor field you don't write is added automatically as an implicit one, in front of the written ones. When its type mentions a written field (here `i: Fin n` mentions `n`), the order is wrong, so write the field out after the one it mentions.

```sw broken
type Fin: Nat → Type =
  | FZero: Fin (Succ n)
  | FSucc (i: Fin n): Fin (Succ n)

type Dep: (n: Nat) → Fin n → Type =
  | Mk (n: Nat): Dep n i
```

```sw fixed
type Fin: Nat → Type =
  | FZero: Fin (Succ n)
  | FSucc (i: Fin n): Fin (Succ n)

type Dep: (n: Nat) → Fin n → Type =
  | Mk (n: Nat) (i: Fin n): Dep n i
```
