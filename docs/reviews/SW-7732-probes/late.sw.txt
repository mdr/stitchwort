import Std (Nat)

def app [a: Prop] [b: Prop] (f: a → b) (x: a): b := f x

-- the binder `h` is bound before its type is known
theorem late ∀ (p: Prop) (q: p → Prop) (k: p) (x: q k): Nat = Nat := app (h => (let y: q h := x; byComputing)) k

-- the same with the type written
theorem written ∀ (p: Prop) (q: p → Prop) (k: p) (x: q k): Nat = Nat := app ((h: p) => (let y: q h := x; byComputing)) k
