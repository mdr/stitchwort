-- In a `def … : Prop` body, `∧`, `∨`, `¬` and `↔` keep their written
-- connective when an operand runs its computation first: the operand runs
-- and the connective is applied to the proposition it gives (SW-7187). A
-- `Bool` body still short-circuits.
import Std (Effect)

type Holder = { inner: Effect.Comp Effect.NoOp Effect.NoRes Nat }

def holderInner (holder: Holder): Effect.Comp Effect.NoOp Effect.NoRes Nat := holder.inner

def fieldsRun (x: Holder): Prop := x.inner + 1 = 3 ∧ x.inner + 1 = 3

def orRun (x: Holder): Prop := x.inner + 1 = 3 ∨ x.inner + 1 = 3

def notRun (x: Holder): Prop := ¬(x.inner + 1 = 3)

def iffRun (x: Holder): Prop := (x.inner + 1 = 3) ↔ (x.inner + 1 = 3)

def fieldsCompared (x y: Holder): Prop := x.inner = y.inner ∧ x.inner = y.inner

def callsCompared (x y: Holder): Prop := holderInner x = holderInner y ∧ holderInner x = holderInner y

def boolAnd (x: Holder): Bool := x.inner + 1 == 3 ∧ x.inner + 1 == 3
