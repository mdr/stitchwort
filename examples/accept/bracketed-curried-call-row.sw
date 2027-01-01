-- Brackets round the first arguments of a call don't change it: the pure
-- `double` doesn't decide the row that it shares with `parse` (SW-9316).
import Std (Fail)

def compose (g: b → {e} c) (f: a → {e} b): a → {e} c := x => g (f x)

def double (n: Nat): Nat := n * 2

def parse (t: Text): {Fail} Nat := if t == "1" then 1 else Fail.fail "not one"

def bracketed (t: Text): {Fail} Nat := (compose double) parse t

def twice (t: Text): {Fail} Nat := ((compose double) parse) t

def inALet (t: Text): {Fail} Nat :=
  let n := (compose double) parse t
  n + 1

def inASum (t: Text): {Fail} Nat := (compose double) parse t + 1

type Scale = { by: Nat }

def Scale.after (s: Scale) (g: Nat → {e} Nat) (f: a → {e} Nat) (x: a): {e} Nat := g (f x) * s.by

def method (s: Scale) (t: Text): {Fail} Nat := (s.after double) parse t

test "in brackets" := Fail.toOption (() => bracketed "1") == Some 2
test "in brackets, failing" := Fail.toOption (() => bracketed "2") == None
test "in two pairs" := Fail.toOption (() => twice "1") == Some 2
test "in a let" := Fail.toOption (() => inALet "1") == Some 3
test "in a sum" := Fail.toOption (() => inASum "1") == Some 3
test "a method" := Fail.toOption (() => method { by = 3 } "1") == Some 6
