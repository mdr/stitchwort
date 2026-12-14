-- A lambda passed where `a -> {Fail} Nat` is expected, with `a` settled by a
-- later argument: when its body is checked, its parameter's type isn't known,
-- so neither is the method `region.cost` names, nor whether it performs. The
-- body waits for it, and is then checked as a computation, so the lambda form
-- is accepted as the name form is (SW-6878).
import Std (Fail, NonEmptyList, Result)

type Region = { size: Nat }

def Region.cost (region: Region): {Fail} Nat := if region.size == 0 then Fail.fail "empty" else region.size

def Region.scaled (region: Region) (factor: Nat): {Fail} Nat := region.cost * factor

def applyTo (f: a → {Fail} Nat) (x: a): {Fail} Nat := f x

def byName (r: Region): {Fail} Nat := applyTo Region.cost r

def byLambda (r: Region): {Fail} Nat := applyTo (region => region.cost) r

-- With an argument after the method.
def byLambdaWithArgument (r: Region): {Fail} Nat := applyTo (region => region.scaled 3) r

-- A field that performs nothing, the same way.
def byLambdaField (r: Region): {Fail} Nat := applyTo (region => region.size) r

theorem productByLambda ∀ (regions: NonEmptyList Region):
    Fail.toResult (() => regions.productBy (region => region.cost))
      = Result.map (Result.traverse regions.toList (x => Fail.toResult (() => x.cost))) (ys => ys.product) :=
  NonEmptyList.productByToResult (region => region.cost) regions

theorem sumByLambda ∀ (regions: NonEmptyList Region):
    Fail.toResult (() => regions.sumBy (region => region.cost))
      = Result.map (Result.traverse regions.toList (x => Fail.toResult (() => x.cost))) (ys => ys.sum) :=
  NonEmptyList.sumByToResult (region => region.cost) regions

test "the lambda runs the method" := Fail.toResult (() => byLambda { size = 4 }) == Ok 4

test "the lambda fails as the method does" := Fail.toResult (() => byLambda { size = 0 }) == Err "empty"

test "an argument after the method" := Fail.toResult (() => byLambdaWithArgument { size = 2 }) == Ok 6

test "a pure field" := Fail.toResult (() => byLambdaField { size = 5 }) == Ok 5
