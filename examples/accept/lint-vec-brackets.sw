-- expect-warning: L-VEC-BRACKETS
-- `VCons x xs`, `VNil` and `Vec.append u v`, written where a `Vec` is already
-- expected, and `VCons` and `VNil` patterns on a `Vec`, are the list
-- literals and list patterns of docs/proposals/vec-literals.md: the lint
-- `vec-brackets` (a hint) says so, and its fix writes them, as the same term.
import Std (Nat, Vec)

def single (x: a): Vec a 1 := VCons x VNil

def pair (x y: a): Vec a 2 := VCons x (VCons y VNil)

def pushFront (x: a) (v: Vec a n): Vec a (Succ n) := VCons x v

def empty: Vec Nat 0 := VNil

def joined (u: Vec a n) (v: Vec a m): Vec a (n + m) := Vec.append u v

def sum: Vec Nat n → Nat
  | VNil => 0
  | VCons x rest => x + sum rest

def swap: Vec a 2 → Vec a 2
  | VCons x (VCons y VNil) => VCons y (VCons x VNil)

def total (v: Vec Nat 2): Nat := match v with | VCons x (VCons y VNil) => x + y
