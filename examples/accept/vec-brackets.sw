-- Where a `Vec` is expected, brackets build and match one
-- (docs/proposals/vec-literals.md, stage 1): `[a, b]` is `VCons a (VCons b
-- VNil)`, `[x, ..v]` is `VCons x v` and `[]` is `VNil`, the same terms, so
-- each `…ByHand` definition has the same hash as the one beside it.
import Std (List, Nat, Vec)

def three: Vec Nat 3 := [1, 2, 3]

def threeByHand: Vec Nat 3 := VCons 1 (VCons 2 (VCons 3 VNil))

def none: Vec Nat 0 := []

def noneByHand: Vec Nat 0 := VNil

def push (x: a) (v: Vec a n): Vec a (Succ n) := [x, ..v]

def pushByHand (x: a) (v: Vec a n): Vec a (Succ n) := VCons x v

-- The length `n + 2` computes to `Succ (Succ n)`, so it converts.
def pushTwo (x y: a) (v: Vec a n): Vec a (n + 2) := [x, y, ..v]

def pushTwoByHand (x y: a) (v: Vec a n): Vec a (n + 2) := VCons x (VCons y v)

-- An unknown length is solved from the literal.
def solved: Nat :=
  let v: Vec Nat _ := [4, 5, 6]
  v.length

-- `[]` and `[x, ..rest]` cover a `Vec`, and refine its length as `VNil` and
-- `VCons` do.
def sum: Vec Nat n → Nat
  | [] => 0
  | [x, ..rest] => x + sum rest

def sumByHand: Vec Nat n → Nat
  | VNil => 0
  | VCons x rest => x + sumByHand rest

-- On a `Vec a 2`, `[x, y]` is the only case.
def swap: Vec a 2 → Vec a 2
  | [x, y] => [y, x]

def swapByHand: Vec a 2 → Vec a 2
  | VCons x (VCons y VNil) => VCons y (VCons x VNil)

-- Items that perform run in order, as in a `List` literal.
def mapPair (f: a → {e} b) (v: Vec a 2): {e} Vec b 2 := match v with | [x, y] => [f x, f y]

-- Where no `Vec` is expected, brackets build a `List`, as before.
def asList: List Nat := [1, 2, 3]

test "built" := three.toList == [1, 2, 3] && push 0 three = [0, 1, 2, 3]
test "matched" := sum three == 6 && swap [1, 2] = [2, 1] && solved == 3
test "by hand" := three = threeByHand ∧ none = noneByHand ∧ pushTwo 7 8 none = [7, 8]
