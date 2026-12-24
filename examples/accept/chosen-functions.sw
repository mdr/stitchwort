-- A function that an `if` or a `match` gives, bound by `let` and then
-- called. In JavaScript the `if` is a conditional expression, called with
-- the function's arguments (SW-8225).
import Std (Bool, IO, List, Nat, Option)

ability Zed where
  zed: () → {Zed} Nat

def zedding (prog: () → {Zed} Nat): Nat :=
  handle prog() with
    | return r => r
    | zed (), resume => resume 5

def add (m n: Nat): {Zed} Nat := zed() + m + n

def times (m n: Nat): {Zed} Nat := zed() * m * n

def next (n: Nat): Nat := n + 1

def double (n: Nat): Nat := n * 2

def under5 (n: Nat) (small: n < 5): Nat := 1

def byBool (b: Bool): {Zed} Nat :=
  let f := if b then add else times
  f 3 4

def byProof (n: Nat): Nat :=
  let f := if h: n < 5 then (m: Nat) => m + under5 n h else double
  f n

def byMatch (x: Option Nat) (b: Bool): Nat :=
  let f := match x with
    | Some _ => if b then next else double
    | None => next
  f 3

def nested (a b: Bool): {Zed} Nat :=
  let f := if a then if b then add else times else add
  f 3 4

def twice (b: Bool): {Zed} Nat :=
  let f := if b then add 1 else times 2
  f 3 + f 4

def direct (b: Bool): Nat := (if b then next else double) 3

def pair (b: Bool): Nat :=
  let (f, g) := if b then (next, double) else (double, next)
  f (g 3)

-- A library function given some of its arguments.
def partly (b: Bool) (xs: List Nat): List Nat :=
  let f := if b then List.append [1] else List.append [2, 3]
  f xs

def chosen: List Nat := [
  zedding (() => byBool True),
  zedding (() => byBool False),
  byProof 4,
  byProof 5,
  byMatch (Some 1) True,
  byMatch (Some 1) False,
  byMatch None False,
  zedding (() => nested True False),
  zedding (() => twice True),
  zedding (() => twice False),
  direct True,
  direct False,
  pair True,
  pair False,
  ..partly False [9]
]

test "the function chosen is the one called" := chosen = [12, 60, 5, 10, 4, 6, 4, 60, 19, 70, 4, 6, 7, 8, 2, 3, 9]

def main (): {IO} () := IO.print "${chosen}"
