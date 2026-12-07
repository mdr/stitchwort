-- Where brackets would not build or match a `Vec` the lint stays quiet: no
-- `Vec` expected (`[x]` there is a `List`), `VCons` used as a function, a
-- length written with `[n := k]`, a user's own `VCons`, and a declaration that
-- allows the lint.
import Std (List, Nat, Vec)

def inferred (x: Nat): Nat := (VCons x VNil).length

def prepend (x: a) (vs: List (Vec a n)): List (Vec a (Succ n)) := vs.map (VCons x)

def named (x: a) (v: Vec a n): Vec a (Succ n) := VCons [n := n] x v

type Mine = | MyNil | MyCons (n: Nat) (rest: Mine)

def mine: Mine := MyCons 1 MyNil

@[allow "vec-brackets"]
def allowed (x: a): Vec a 1 := VCons x VNil

-- Brackets already written.
def written (x: a) (v: Vec a n): Vec a (Succ n) := [x, ..v]

def first: Vec a (Succ n) → a
  | [x, .._] => x
