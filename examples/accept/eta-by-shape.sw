-- Eta by shape (docs/proposals/record-eta.md §6.1, D2499; record eta
-- stage 3): every one-constructor, non-recursive type in `Type` with a
-- field that isn't a proof is its constructor applied to its fields, not
-- only types declared as records. So a pair is its two halves, and a
-- function that matches a pair computes on an unknown one.
import Std (Either, List)

def swap: (a, b) → (b, a)
  | (x, y) => (y, x)

theorem pairIsItsHalves ∀ (p: (Nat, Bool)): p = (p.fst, p.snd) := byComputing

theorem swapFirst ∀ (p: (Nat, Bool)): (swap p).fst = p.snd := byComputing

theorem swapTwice ∀ (p: (Nat, Bool)): swap (swap p) = p := byComputing

-- Nested pairs come apart all the way down.
def assoc: ((a, b), c) → (a, (b, c))
  | ((x, y), z) => (x, (y, z))

def unassoc: (a, (b, c)) → ((a, b), c)
  | (x, (y, z)) => ((x, y), z)

theorem unassocAssoc ∀ (t: ((Nat, Bool), Text)): unassoc (assoc t) = t := byComputing

-- The unifier fills `?x` and `?y` from `p`: `(?x, ?y)` against `p` solves
-- `?x := p.fst` and `?y := p.snd`.
def firstOfSame [x: Nat] [y: Bool] (same: (x, y) = (x, y)): Nat := x

theorem holesThroughAPair ∀ (p: (Nat, Bool)) (same: p = p): firstOfSame same = p.fst := byComputing

-- A pattern lambda's halves are the pair's fields.
theorem patternLambda ∀ (rows: List (Nat, Text)):
    rows.map ((row, pixels) => (pixels, row)) = rows.map (p => (p.snd, p.fst)) :=
  byComputing

-- Any one-constructor type, written with `|`.
type Wrapper = | Wrap (inner: Nat)

theorem wrapperIsItsField ∀ (w: Wrapper): w = Wrap w.inner := byComputing

theorem charIsItsFields ∀ (c: Char): c = MkChar c.code c.valid := byComputing

theorem textIsItsCharacters ∀ (t: Text): t = MkText t.chars := byComputing

-- A product distributes over a sum. Inside each arm the pair is unknown,
-- and `distribute` and `factor` still compute on it: no need to split the
-- pair by hand.
def distribute: (a, Either b c) → Either (a, b) (a, c)
  | (x, Left y) => Left (x, y)
  | (x, Right z) => Right (x, z)

def factor: Either (a, b) (a, c) → (a, Either b c)
  | Left (x, y) => (x, Left y)
  | Right (x, z) => (x, Right z)

theorem distributeFactor ∀ (e: Either (a, b) (a, c)): distribute (factor e) = e := match e with
  | Left _ => byComputing
  | Right _ => byComputing
