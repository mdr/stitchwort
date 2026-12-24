-- A lambda's parameter bound before its type is known is still a proof
-- once the type turns out to be a proposition: `h` is bound while `app`'s
-- `a` is unknown, and `q h` is `q k` because any two proofs of `p` are
-- equal.
import Std (Nat)

def app [a b: Prop] (f: a → b) (x: a): b := f x

theorem late ∀ (p: Prop) (q: p → Prop) (k: p) (x: q k): Nat = Nat := app (h => (let y: q h := x; byComputing)) k

-- Two such parameters, compared with each other.
theorem both ∀ (p: Prop) (q: p → Prop) (k: p): Nat = Nat :=
  app (h => app (j => (let f: q h → q j := (z => z); byComputing)) k) k

-- A clause lambda's.
theorem clause ∀ (p: Prop) (q: p → Prop) (k: p) (x: q k): Nat = Nat :=
  app (match | h => (let y: q h := x; byComputing)) k

-- An unannotated local function's.
theorem local ∀ (p: Prop) (q: p → Prop) (k: p) (x: q k): Nat = Nat :=
  let f := (h => (let y: q h := x; (byComputing: Nat = Nat)))
  f k
