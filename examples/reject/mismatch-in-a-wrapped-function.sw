-- expect-error: E-TYPE-MISMATCH
-- `rule` and `x => rule x` are one function, and `x => x + 1` and `y => y + 1`
-- too: a mismatch prints both sides in one form, so that neither looks like the
-- difference (SW-8770). In `number` the difference is the number. In the others
-- it is in an argument that the compiler fills in, which is then shown.
import Std (Nat)

interface Weight (a: Type) = { weigh: a → Nat }

def weighed [a: Type] [auto w: Weight a] (x: a): Nat := w.weigh x

theorem number ∀ (holds: (Nat → Prop) → Nat → Prop) (rule: Nat → Prop) (h: holds (x => rule x) 1): holds rule 2 := h

theorem filledIn ∀ (holds: (Nat → Nat) → Prop) (light heavy: Weight Nat) (h: holds (n => weighed [w := light] n)):
    holds (weighed [w := heavy]) :=
  h

theorem binders ∀ (holds: (Nat → Nat) → [k: Nat] → Prop) (h: holds (x => x + 1) [k := 1]):
    holds (y => y + 1) [k := 2] :=
  h

theorem computed ∀ (f: Nat → Nat) (g: (Nat → Nat) → [k: Nat] → Nat): g (x => f x) [k := 1] = g f [k := 2] := byComputing
