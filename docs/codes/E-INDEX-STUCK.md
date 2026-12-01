# E-INDEX-STUCK: Matching an indexed type can't decide a constructor

When matching a value of an indexed type such as `Vec a (n + m)`, the constructor's index must be unified with the scrutinee's. Here it neither succeeds nor conflicts, so the checker can't say whether a constructor can occur. Match on the index first, or state the type with a plain variable.

```sw broken
type Vec (a: Type): Nat → Type =
  | VNil: Vec a 0
  | VCons (x: a) (xs: Vec a n): Vec a (Succ n)

def lengthOfSum: Vec a (n + m) → Nat
  | VNil      => 0
  | VCons _ _ => 1
```

```sw fixed
type Vec (a: Type): Nat → Type =
  | VNil: Vec a 0
  | VCons (x: a) (xs: Vec a n): Vec a (Succ n)

def lengthOfSum: Vec a n → Nat
  | VNil      => 0
  | VCons _ _ => 1
```
