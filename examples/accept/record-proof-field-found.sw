-- A record literal `{ … }` or a named construction `C { … }` may leave out
-- a proof field (one whose declared type is a proposition) that has no
-- default: it is found as an `[auto]` argument's proof is, from a fact in
-- scope, a check that can be run, or a short step from the facts
-- (docs/proposals/effectful-let-facts.md §4(c1), D4091).

import Std (CommutativeRing, Fail, Int, List, Nat, Option, Text)

type Headed = { items: List Nat, first: Nat, isHead: items.head = Some first }

-- After an `orFail` `let`: the fact is `xs.head = Some first`.
def headed (xs: List Nat): {Fail} Headed :=
  let first := xs.head |> .orFail "empty"
  { items = xs, first }

type Space = {
  width: Nat,
  height: Nat,
  widthPositive: width ≠ 0,
  heightPositive: height ≠ 0
}

-- After `ensure` with `&&`: its fact `(width != 0 && height != 0) = True`
-- reads as `width ≠ 0 ∧ height ≠ 0`, each side a field. The first arm's
-- proofs are decided: `101 ≠ 0` is a closed check.
def Space.fromArgs (args: List Text): {Fail} Space :=
  let usage := "expected a width and a height above 0"
  match args with
    | [] => { width = 101, height = 103 }
    | [widthText, heightText] =>
      let width := widthText.toNat |> .getOrElse 0
      let height := heightText.toNat |> .getOrElse 0
      Fail.ensure (width != 0 && height != 0) usage
      { width, height }
    | _ => Fail.fail usage

type Seed = { letters: List Char, long: 2 ≤ letters.length }

-- After `ensure` with `>=`.
def Seed.ensured (letters: List Char): {Fail} Seed :=
  Fail.ensure (letters.length >= 2) "the seed needs at least two letters"
  { letters }

-- In an `if`'s branch, unnamed.
def Seed.checked (letters: List Char): {Fail} Seed :=
  if 2 ≤ letters.length then { letters } else Fail.fail "the seed needs at least two letters"

-- A named construction.
type Shape = | Square { side: Nat, positive: side ≠ 0 } | Dot

def unitSquare: Shape := Square { side = 1 }

def square (side: Nat): Shape := if side ≠ 0 then Square { side } else Dot

-- An interface's law left out (a named alternative, as the orphan rule
-- asks here): `ofNatZero`, `OfNat 0 = Add.zero`, is
-- decided.
def intRing: CommutativeRing Int := {
  neg = Int.instNeg,
  mul = Int.instMul,
  mulComm = Int.mulComm,
  mulAdd = Int.mulDistribLeft,
  ofNat = OfNat,
  ofNatSucc = k => byComputing,
  pow = Int.pow,
  powZero = x => byComputing,
  powSucc = x k => byComputing
}

-- A record with defaults: the default is filled first, then the proof
-- about it is decided.
type Counted = { n: Nat := 1, positive: n ≠ 0 }

def counted: Counted := {}

-- Fields written out of order: the goal is about the values given.
def headedSwapped (xs: List Nat): {Fail} Headed :=
  let first := xs.head |> .orFail "empty"
  { first, items = xs }

-- A goal about the record's parameter.
type Pos (n: Nat) = { ok: n ≠ 0 }

def three: Pos 3 := {}

-- A goal with an unknown in it: `C {}` has no expected type, so `n` is
-- unknown where the field is left out; the proof is found once `n` is 2.
type Tagged (n: Nat) = | Tag { above: n > 0 }

def tagged: Tagged 2 :=
  let tag := Tag {}
  tag

-- A field that's given keeps its term.
def given: Seed := { letters = ['a', 'b'], long = byComputing }

test "found fields" :=
  Fail.toOption (() => (Space.fromArgs ["11", "7"]).width) == Some 11
    && Fail.toOption (() => (Space.fromArgs ["0", "7"]).width) == None
    && Fail.toOption (() => (headed [3, 4]).first) == Some 3
