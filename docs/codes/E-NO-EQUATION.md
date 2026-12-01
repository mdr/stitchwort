# E-NO-EQUATION: An equation the source implies but the compiler didn't make

A definition by arms gets an equation for each arm, `f.eq1`, `f.eq2` and so on, where one can be stated and proved. An arm after an overlapping arm, or one on an indexed family whose overlap hypothesis would compare different indices, can get none, and naming it is this error. Use the equations that exist, or `f.unfold` and a `match`.

```sw broken
import Std (Nat)

type Vec (a: Type): Nat → Type =
  | VNil: Vec a 0
  | VCons (x: a) (xs: Vec a n): Vec a (Succ n)

def short: Vec Nat n → Nat
  | VNil => 0
  | VCons _x VNil => 1
  | _v => 2

theorem shortOther [n: Nat] (v: Vec Nat n): short v = 2 := short.eq3 v
```

```sw fixed
import Std (Nat)

type Vec (a: Type): Nat → Type =
  | VNil: Vec a 0
  | VCons (x: a) (xs: Vec a n): Vec a (Succ n)

def short: Vec Nat n → Nat
  | VNil => 0
  | VCons _x VNil => 1
  | _v => 2

theorem shortEmpty: short VNil = 0 := short.eq1
```
