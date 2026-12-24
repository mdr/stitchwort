-- A function that an `if` or a `match` gives, bound by `let` and then
-- called: the `if` is a conditional expression, called with the function's
-- arguments. The module once called `Bool.ifThenElse` or `Decidable.elim`
-- there without defining it (SW-8225).
--
-- run: byBool True 3
-- run: byBool False 3
-- run: byProof 4
-- run: byProof 5
-- run: byMatch (Some 1) True
-- run: byMatch (Some 1) False
-- run: byMatch None False
-- run: partly True [9]
-- run: partly False [9]

import Std (List)

def next (n: Nat): Nat := n + 1

def double (n: Nat): Nat := n * 2

def under5 (n: Nat) (small: n < 5): Nat := 1

export def byBool (b: Bool) (n: Nat): Nat :=
  let f := if b then next else double
  f n

export def byProof (n: Nat): Nat :=
  let f := if h: n < 5 then (m: Nat) => m + under5 n h else double
  f n

export def byMatch (x: Option Nat) (b: Bool): Nat :=
  let f := match x with
    | Some _ => if b then next else double
    | None => next
  f 3

export def partly (b: Bool) (xs: List Nat): List Nat :=
  let f := if b then List.append [1] else List.append [2, 3]
  f xs
