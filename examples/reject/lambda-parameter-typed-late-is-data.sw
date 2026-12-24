-- expect-error: E-TYPE-MISMATCH
-- A lambda's parameter bound before its type is known, whose type turns
-- out to be data, is compared by value: `q n` isn't `q m`, and `q n` isn't
-- `q 1`. Only a parameter whose type turns out to be a proposition is equal
-- to every other proof of it (`examples/accept/proof-binder-typed-late.sw`).
import Std (Nat)

def app [a b: Type] (f: a → b) (x: a): b := f x

def appP [a b: Prop] (f: a → b) (x: a): b := f x

theorem dataLate ∀ (q: Nat → Prop) (x: q 1): Nat = Nat :=
  app (n => app (m => (let y: q n → q m := (z => z); (byComputing: Nat = Nat))) 2) 1

-- Beside a parameter that is a proof.
theorem mixed ∀ (p: Prop) (q: Nat → Prop) (k: p) (x: q 1): Nat = Nat :=
  appP (h => app (n => (let y: q n := x; (byComputing: Nat = Nat))) 3) k
