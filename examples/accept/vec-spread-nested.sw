-- A spread's operand that is itself a list literal is checked as a `Vec`
-- literal, so spreads nest: `[..u, ..[..v, ..w]]` is `Vec.append u (Vec.append
-- v w)`, with its length `n + (m + k)` worked out.
import Std (Nat, Vec)

def nested (u: Vec a n) (v: Vec a m) (w: Vec a k): Vec a (n + (m + k)) := [..u, ..[..v, ..w]]

def nestedByHand (u: Vec a n) (v: Vec a m) (w: Vec a k): Vec a (n + (m + k)) := Vec.append u (Vec.append v w)

-- Nested on the left, and mixed with plain items.
def leftNested (u: Vec a n) (v: Vec a m) (w: Vec a k): Vec a (n + m + k) := [..[..u, ..v], ..w]

def mixed (x y: a) (v: Vec a n) (w: Vec a m): Vec a (Succ (n + Succ m)) := [x, ..[..v, y, ..w]]

-- A variable and a plain literal as operands still work.
def plain (u: Vec a n) (x: a): Vec a (n + 2) := [..u, ..[x, x]]

-- A length that has to be computed.
def computed: Nat :=
  let v: Vec Nat _ := [..Vec.replicate 2 0, ..[..Vec.replicate 3 4, 1]]
  v.length

test "nested" :=
  (nested [1] [2] [3, 4]).toList == [1, 2, 3, 4]
    && (leftNested [1] [2] [3, 4]).toList == [1, 2, 3, 4]
    && (mixed 0 9 [1] [2, 3]).toList == [0, 1, 9, 2, 3]
    && (plain [1] 5).toList == [1, 5, 5]
    && computed == 6
test "by hand" := nested [1] [2] [3] = nestedByHand [1] [2] [3]
