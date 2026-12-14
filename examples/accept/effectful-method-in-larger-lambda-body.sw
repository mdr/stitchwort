-- A lambda passed where `a -> {Fail} Nat` is expected, with `a` settled by a
-- later argument, whose body uses a method of its parameter inside a larger
-- expression: when the body is checked, neither the method `region.cost`
-- names nor whether it performs is known. The call runs first, waiting for
-- its method, and the rest of the body is checked at once with a variable
-- in its place, so `other region` can still say what `region` is (SW-6894).
import Std (Fail, NonEmptyList, Result)

type Region = { size: Nat }

def Region.cost (region: Region): {Fail} Nat := if region.size == 0 then Fail.fail "empty" else region.size

def other (region: Region): Nat := region.size

def regionOf (n: Nat): Region := { size = n }

def applyTo (f: a → {Fail} Nat) (x: a): {Fail} Nat := f x

def mapFail (f: a → {Fail} b) (xs: List a): {Fail} List b := match xs with
  | [] => []
  | [x, ..rest] => [f x, ..mapFail f rest]

def mapPoly (f: a → {e} b) (xs: List a): {e} List b := match xs with
  | [] => []
  | [x, ..rest] => [f x, ..mapPoly f rest]

def plusOne (r: Region): {Fail} Nat := applyTo (region => region.cost + 1) r

def viaLet (r: Region): {Fail} Nat := applyTo (region => (let c := region.cost; c)) r

def twice (r: Region): {Fail} Nat := applyTo (region => region.cost + region.cost) r

def inCondition (r: Region): {Fail} Nat := applyTo (region => if region.cost > 2 then 1 else 0) r

def matchOnLet (r: Region): {Fail} Nat :=
  applyTo
    (region =>
      let c := region.cost
      match c with
        | 1 => 10
        | n => n)
    r

def matchOnCall (r: Region): {Fail} Nat :=
  applyTo
    (region =>
      match region.cost with
        | 1 => 10
        | n => n)
    r

def matchOnPureCall (r: Region): List Nat :=
  mapPoly
    (region =>
      match region.size with
        | 1 => 10
        | n => n)
    [r]

def Region.big (region: Region): {Fail} Bool := region.cost > 2

def matchOnCallPattern (r: Region): {Fail} Nat :=
  applyTo
    (region =>
      match region.big with
        | True => 1
        | False => 0)
    r

def inList (rs: List Region): {Fail} List (List Nat) := mapFail (region => [region.cost, region.size]) rs

-- `region`'s type is known only once `other region` is checked.
def fromBody (f: a → {Fail} Nat) (make: Nat → a): {Fail} Nat := f (make 3)

def bodySays: {Fail} Nat := fromBody (region => other region + region.cost) regionOf

-- A row variable: effectful where the method is, pure where it isn't.
def polyEffectful (rs: List Region): {Fail} List Nat := mapPoly (region => region.cost + 1) rs

def polyPure (rs: List Region): List Nat := mapPoly (region => region.size + 1) rs

theorem productPlusOne ∀ (regions: NonEmptyList Region):
    Fail.toResult (() => regions.productBy (region => region.cost + 1))
      = Result.map (Result.traverse regions.toList (x => Fail.toResult (() => x.cost + 1))) (ys => ys.product) :=
  NonEmptyList.productByToResult (region => region.cost + 1) regions

test "plus one" := Fail.toResult (() => plusOne (regionOf 4)) == Ok 5

test "the let fails as the method does" := Fail.toResult (() => viaLet (regionOf 0)) == Err "empty"

test "twice" := Fail.toResult (() => twice (regionOf 2)) == Ok 4

test "in a condition" := Fail.toResult (() => inCondition (regionOf 5)) == Ok 1

test "a match on the result" := Fail.toResult (() => matchOnLet (regionOf 1)) == Ok 10

test "a match on the call" := Fail.toResult (() => matchOnCall (regionOf 1)) == Ok 10

test "a match on the call, other branch" := Fail.toResult (() => matchOnCall (regionOf 7)) == Ok 7

test "a match on the call fails as the method does" := Fail.toResult (() => matchOnCall (regionOf 0)) == Err "empty"

test "a match on a pure call" := matchOnPureCall (regionOf 1) == [10]

test "a match on a Bool call" := Fail.toResult (() => matchOnCallPattern (regionOf 4)) == Ok 1

test "in a list" := Fail.toResult (() => inList [regionOf 3, regionOf 1]) == Ok [[3, 3], [1, 1]]

test "the body says the type" := Fail.toResult (() => bodySays) == Ok 6

test "a row variable, effectful" := Fail.toResult (() => polyEffectful [regionOf 3, regionOf 0]) == Err "empty"

test "a row variable, pure" := polyPure [regionOf 3] == [4]
