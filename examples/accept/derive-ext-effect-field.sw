-- A record with an effect computation as a field is accepted and gets its
-- generated `T.ext` (SW-7178, SW-7185). An operand of `=` that reads such a
-- field (`x.inner`, `x.a.b`) is compared as written, like `Holder.inner x`,
-- not run (D1140 (a)).
import Std (Effect)

type Holder = { inner: Effect.Comp Effect.NoOp Effect.NoRes Nat }

type Outer = { holder: Holder }

def holderInner (holder: Holder): Effect.Comp Effect.NoOp Effect.NoRes Nat := holder.inner

theorem fieldIsDone ∀ (x: Holder) (h: x.inner = Effect.Comp.Done 3): Holder.inner x = Effect.Comp.Done 3 := h

theorem twoFieldsEqual ∀ (x y: Holder) (h: x.inner = y.inner): Holder.inner x = Holder.inner y := h

theorem nestedFieldsEqual ∀ (x y: Outer)
    (h: x.holder.inner = y.holder.inner):
    Holder.inner x.holder = Holder.inner y.holder :=
  h

theorem holdersEqual ∀ (x y: Holder) (h: x.inner = y.inner): x = y := Holder.ext x y h

-- An annotation whose type is a computation type checks its expression as
-- written, not run (SW-7186): a variable, a field and a call; as an operand
-- of `=` it is compared as a computation. An annotation with another type
-- is unchanged.
def annotatedVar (c: Effect.Comp Effect.NoOp Effect.NoRes Nat): Effect.Comp Effect.NoOp Effect.NoRes Nat :=
  (c: Effect.Comp Effect.NoOp Effect.NoRes Nat)

def annotatedField (x: Holder): Effect.Comp Effect.NoOp Effect.NoRes Nat :=
  (x.inner: Effect.Comp Effect.NoOp Effect.NoRes Nat)

def annotatedCall (x: Holder): Effect.Comp Effect.NoOp Effect.NoRes Nat :=
  (Holder.inner x: Effect.Comp Effect.NoOp Effect.NoRes Nat)

theorem annotatedVarEqual ∀ (c d: Effect.Comp Effect.NoOp Effect.NoRes Nat)
    (h: (c: Effect.Comp Effect.NoOp Effect.NoRes Nat) = d):
    c = d :=
  h

theorem annotatedFieldEqual ∀ (x y: Holder)
    (h: (x.inner: Effect.Comp Effect.NoOp Effect.NoRes Nat) = y.inner):
    Holder.inner x = Holder.inner y :=
  h

theorem annotatedFieldIsDone ∀ (x: Holder)
    (h: (x.inner: Effect.Comp Effect.NoOp Effect.NoRes Nat) = Effect.Comp.Done 3):
    Holder.inner x = Effect.Comp.Done 3 :=
  h

def annotatedNat (n: Nat): Nat := (n: Nat)

theorem annotatedNatEqual ∀ (n: Nat) (h: (n: Nat) = 3): n = 3 := h
