-- expect-error: E-REFL
-- As refl-false-on-huge-let-chain.sw, beside a type that is abstract outside
-- its home (`Bag`): `byComputing` then also asks whether the equation holds with
-- what is sealed there unfolded, which a side too large to write out leaves
-- unasked rather than ending the check.
import Std (Bag, Eq, Nat)

def same (bag: Bag Nat): Bag Nat := bag

def g (a b: Nat): Nat := a + b

theorem big: 1 = 1 :=
  let t0 := 1
  let t1 := g t0 t0
  let t2 := g t1 t1
  let t3 := g t2 t2
  let t4 := g t3 t3
  let t5 := g t4 t4
  let t6 := g t5 t5
  let t7 := g t6 t6
  let t8 := g t7 t7
  let t9 := g t8 t8
  let t10 := g t9 t9
  let t11 := g t10 t10
  let t12 := g t11 t11
  let t13 := g t12 t12
  let t14 := g t13 t13
  let t15 := g t14 t14
  let t16 := g t15 t15
  let t17 := g t16 t16
  let t18 := g t17 t17
  let t19 := g t18 t18
  let t20 := g t19 t19
  let p: t20 = 0 := byComputing
  byComputing
