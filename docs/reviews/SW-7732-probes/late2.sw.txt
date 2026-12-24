import Std (Nat, Option, List)

def app [a: Prop] [b: Prop] (f: a → b) (x: a): b := f x
def flip [a: Prop] [b: Prop] (x: a) (f: a → b): b := f x

-- A: the argument that fixes the type comes first: checks
theorem first ∀ (p: Prop) (q: p → Prop) (k: p) (x: q k): Nat = Nat := flip k (h => (let y: q h := x; byComputing))

-- B: two late binders compared with each other
theorem both ∀ (p: Prop) (q: p → Prop) (k: p): Nat = Nat :=
  app (h => app (j => (let f: q h → q j := (z => z); byComputing)) k) k

-- C: a late binder in a clause lambda
theorem clause ∀ (p: Prop) (q: p → Prop) (k: p) (x: q k): Nat = Nat := app (match | h => (let y: q h := x; byComputing)) k

-- D: a local definition's unannotated parameter
theorem local ∀ (p: Prop) (q: p → Prop) (k: p) (x: q k): Nat = Nat :=
  let f := (h => (let y: q h := x; (byComputing: Nat = Nat)))
  f k
