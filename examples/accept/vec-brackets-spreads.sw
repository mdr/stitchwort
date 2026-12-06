-- Spreads anywhere in a `Vec` literal (docs/proposals/vec-literals.md, stage
-- 2): a spread that isn't last is `Vec.append`, so `[..u, x, ..v]` is
-- `Vec.append u (VCons x v)`, the same term as the call written by hand, and
-- each `…ByHand` definition has the same hash as the one beside it.
import Std (Nat, Vec)

-- `n + Succ 0` computes to `Succ n`.
def pushBack (v: Vec a n) (x: a): Vec a (Succ n) := [..v, x]

def pushBackByHand (v: Vec a n) (x: a): Vec a (Succ n) := Vec.append v (VCons x VNil)

def joined (u: Vec a n) (v: Vec a m): Vec a (n + m) := [..u, ..v]

def joinedByHand (u: Vec a n) (v: Vec a m): Vec a (n + m) := Vec.append u v

-- `n + Succ m` computes to `Succ (n + m)`.
def between (x: a) (u: Vec a n) (v: Vec a m): Vec a (Succ (n + m)) := [..u, x, ..v]

def betweenByHand (x: a) (u: Vec a n) (v: Vec a m): Vec a (Succ (n + m)) := Vec.append u (VCons x v)

def framed (x y: a) (v: Vec a n): Vec a (n + 2) := [x, ..v, y]

def framedByHand (x y: a) (v: Vec a n): Vec a (n + 2) := VCons x (Vec.append v (VCons y VNil))

-- Several spreads nest to the right, as `+` does in the length.
def three (u: Vec a n) (v: Vec a m) (w: Vec a k): Vec a (n + (m + k)) := [..u, ..v, ..w]

def threeByHand (u: Vec a n) (v: Vec a m) (w: Vec a k): Vec a (n + (m + k)) := Vec.append u (Vec.append v w)

-- A length in another order is a theorem away: cast along it.
def swapped (u: Vec a n) (v: Vec a m): Vec a (m + n) := ([..u, ..v]: Vec a (n + m)).cast (Nat.addComm n m)

-- An unknown length is solved from the literal.
def solved: Nat :=
  let v: Vec Nat _ := [..Vec.replicate 2 0, 1, ..Vec.replicate 3 4]
  v.length

test "built" :=
  (pushBack [1, 2] 3).toList == [1, 2, 3]
    && (between 0 [1, 2] [3]).toList == [1, 2, 0, 3]
    && (framed 1 2 [5]).toList == [1, 5, 2]
    && (three [1] [] [2, 3]).toList == [1, 2, 3]
    && (swapped [1] [2, 3]).toList == [1, 2, 3]
    && solved == 6
test "by hand" := between 0 [1] [2] = betweenByHand 0 [1] [2] ∧ framed 1 2 [5] = [1, 5, 2]
