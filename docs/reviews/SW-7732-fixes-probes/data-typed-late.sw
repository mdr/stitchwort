import Std (Nat, Bool)

def app [a: Type] [b: Type] (f: a → b) (x: a): b := f x
def appP [a: Prop] [b: Prop] (f: a → b) (x: a): b := f x

-- a parameter typed late as data: two of them are different values
theorem dataLate ∀ (q: Nat → Prop) (x: q 1): Nat = Nat :=
  app (n => app (m => (let y: q n → q m := (z => z); (byComputing: Nat = Nat))) 2) 1

-- a parameter typed late as data, against a proof-typed-late neighbour
theorem mixed ∀ (p: Prop) (q: Nat → Prop) (k: p) (x: q 1): Nat = Nat :=
  appP (h => app (n => (let y: q n := x; (byComputing: Nat = Nat))) 3) k
