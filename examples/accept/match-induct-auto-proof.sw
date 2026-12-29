-- `match induct` on a function that takes a proof as an `auto` argument
-- (SW-9095). It may be left out of the call or given by name, and may be any
-- proof, not only a variable. Each case binds it with its other variables.
import Std (Eq, List, Nat)

def get: (xs: List a) → (i: Nat) → [auto ok: i < xs.length] → a
  | [x, ..rest], 0 => x
  | [x, ..rest], Succ i => get rest i

theorem getMember ∀ (xs: List a) (i: Nat) [auto ok: i < xs.length]: get xs i ∈ xs := match induct (get xs i) with
  | eq1 _ x rest => Inl byComputing
  | eq2 x rest i ok ih => Inr ih

-- By name. `mapped`, whose type mentions the call's variables, is a premise
-- of each induction hypothesis.
theorem getMap ∀ (f: a → b) (xs: List a) (i: Nat)
    [auto ok: i < xs.length]
    [auto mapped: i < (xs.map f).length]:
    get (xs.map f) i = f (get xs i) :=
  match induct (get xs i [ok := ok]) with
    | eq1 _ x rest => byComputing
    | eq2 x rest i ok ih => ih mapped

-- A proof that isn't a variable.
theorem getMemberOfBoth ∀ (xs: List a) (i: Nat) (both: 0 < i ∧ i < xs.length): get xs i [ok := both.right] ∈ xs :=
  match induct (get xs i [ok := both.right]) with
    | eq1 _ x rest => Inl byComputing
    | eq2 x rest i ok ih => Inr (getMember rest i)

-- An implicit argument is a variable as an explicit one is.
def climb [left: Nat] (from: Nat): Nat
    decreasing left
:=
  if h: 0 < left then climb [left := left - 1] (from + 1) else from

theorem climbs ∀ (left from: Nat): from ≤ climb [left := left] from := match induct (climb [left := left] from) with
  | eqIfTrue left from h ih => arithmetic
  | eqIfFalse left from notH => arithmetic
