-- A constructor's implicit fields are the compiler's, so a goal leaves them
-- out as it does an application's implicit arguments: `SCons x v`, not
-- `SCons n x v`.
import Std (Nat)

type Seq (a: Type): Nat → Type =
  | SNil: Seq a 0
  | SCons (x: a) (xs: Seq a n): Seq a (Succ n)

theorem twoMore ∀ (x y: Nat) (v: Seq Nat n): SCons x (SCons y v) = SCons y (SCons x v) := ?

theorem closed: (SCons 1 (SCons 2 SNil): Seq Nat 2) = SCons 1 (SCons 2 SNil) := ?
