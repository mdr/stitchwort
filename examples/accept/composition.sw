-- Function composition (docs/proposals/composition.md): `g ∘ f` is `g`
-- after `f`, `g << f` is the same, and `f >> g` is the same term written
-- in the order the functions run.

import Std (Either, Fail, Function, id)

def double (n: Nat): Nat := n * 2

def succ (n: Nat): Nat := n + 1

-- The three spellings, and `Function.compose` called by name.
test "spellings" :=
  (double ∘ succ) 3 == 8 && (double << succ) 3 == 8 && (succ >> double) 3 == 8 && Function.compose double succ 3 == 8

-- Tighter than arithmetic, looser than application: `double ∘ succ 3` would
-- be `double ∘ 4`.
test "precedence" := 1 + (double ∘ succ) 2 == 7 && [1, 2].map (double ∘ succ) == [4, 6]

-- `∘` groups to the right and `>>` to the left, to the same term.
test "chains" := (succ ∘ double ∘ succ) 1 == 5 && (succ >> double >> succ) 1 == 5

-- A pipe applies the composite to the value.
test "piped" := 3 |> double ∘ succ == 8 && 3 |> succ >> double == 8

-- Sections, and the operator as a function of two arguments.
test "sections" :=
  (∘ succ) double 3 == 8 && (double ∘) succ 3 == 8 && (>> double) succ 3 == 8 && (succ >>) double 3 == 8

-- The operator alone, `(∘)`, is `g f => g ∘ f`, called in place or given
-- one function.
test "bare operator" :=
  (∘) double succ 3 == 8 && (>>) double succ 3 == 7 && [succ].map ((∘) double) |> .map (h => h 3) == [8]

type Person = { name: Text, age: Nat }

def people: List Person := [{ name = "Ann", age = 30 }, { name = "Bo", age = 4 }]

-- A method section stops before the operator: `.age >> double` composes
-- the section `x => x.age` with `double`.
test "method section" := people.map (.age >> double) == [60, 8] && people.map (double ∘ .age) == [60, 8]

-- A forward chain names the steps in the order they run.
def pipeline: Nat → Nat := succ >> double >> succ

test "pipeline" := pipeline 1 == 5

-- Effectful functions compose: the composite performs what they do, even
-- when the pure one comes first (SW-5435).
def parse (t: Text): {Fail} Nat := if t == "1" then 1 else Fail.fail "not one"

def doubleParsed: Text → {Fail} Nat := double ∘ parse

def doubleParsedAt (t: Text): {Fail} Nat := (double ∘ parse) t

def parsedForward (t: Text): {Fail} Nat := (parse >> double) t

test "effectful" :=
  Fail.toOption (() => doubleParsed "1") == Some 2
    && Fail.toOption (() => doubleParsedAt "2") == None
    && Fail.toOption (() => parsedForward "1") == Some 2

-- Laws hold by computing: the composite unfolds, and grouping doesn't
-- matter.
theorem composeUnfolds ∀ (x: Nat): (double ∘ succ) x = double (succ x) := byComputing

theorem forwardIsBackward: succ >> double = double ∘ succ := byComputing

theorem regrouped: (succ ∘ double) ∘ succ = succ ∘ (double ∘ succ) := Function.composeAssoc succ double succ

-- The motivating shape (SW-5431): a left inverse, stated with `∘` and
-- proved pointwise.
def distribute (p: (a, Either b c)): Either (a, b) (a, c) := match p with
  | (x, Left y) => Left (x, y)
  | (x, Right z) => Right (x, z)

def factor (e: Either (a, b) (a, c)): (a, Either b c) := match e with
  | Left (x, y) => (x, Left y)
  | Right (x, z) => (x, Right z)

theorem factorDistribute ∀ (p: (a, Either b c)): factor (distribute p) = p := match p with
  | (x, Left y) => byComputing
  | (x, Right z) => byComputing

theorem factorAfterDistribute: factor ∘ distribute = ((p: (Nat, Either Bool Text)) => p) :=
  Function.ext factorDistribute

-- The same with `id`, by name: `Function.leftInverse` is `Function.ext`
-- with the equation spelled `g ∘ f = id`.
theorem factorLeftInverse: factor ∘ distribute = (id: (Nat, Either Bool Text) → (Nat, Either Bool Text)) :=
  Function.leftInverse factorDistribute
