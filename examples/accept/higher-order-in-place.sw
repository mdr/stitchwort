-- expect-warning: W-NO-EFFECT
-- Higher-order code that composes functions without writing their types
-- (SW-5451): a lambda called in place takes its parameters' types from
-- its arguments, a fold of pure functions settles its row as the empty
-- one when its result is applied, and a bracketed call `(f a) b` performs
-- what `f a b` does.

import Std (Fail, Function, id)

def double (n: Nat): Nat := n * 2

def succ (n: Nat): Nat := n + 1

-- A lambda called in place whose body applies its parameters: `g`'s type
-- comes from `double`, not from the body.
test "lambda in place" := (g f => x => g (f x)) double succ 3 == 8

-- `(∘)` is such a lambda, `g f => g ∘ f`.
test "bare operator in place" := (∘) double succ 3 == 8

test "bare operator given one function" := [succ].map ((∘) double) |> .map (h => h 3) == [8]

-- A fold of pure functions, applied: its row is the empty one.
test "fold of functions" := [double, succ].foldRight id (g f => x => g (f x)) 1 == 4

-- The same with `Function.compose`, whose row is unknown when `id`'s type
-- is solved: that type is then `{e} Nat`, and `Nat` once `e` is empty
-- (SW-5466).
test "fold of compositions" := [double].foldRight id (g f => Function.compose g f) 1 == 2

test "fold of the bare operator" := [double, succ].foldRight id (∘) 1 == 4

def parse (t: Text): {Fail} Nat := if t == "1" then 1 else Fail.fail "not one"

def add (a b: Text): {Fail} Nat := parse a + parse b

-- `(add t) t` performs what `add t t` does.
def addBracketed (t: Text): {Fail} Nat := (add t) t

def addInPlace (t: Text): {Fail} Nat := ((a b => parse a + parse b) t) t

test "bracketed call performs" :=
  Fail.toOption (() => addBracketed "1") == Some 2 && Fail.toOption (() => addInPlace "1") == Some 2

-- A lambda called in place whose body is a sequence performs what its
-- lines do: here nothing, so each call is a plain `Nat` (SW-5490).
def sequenceInPlace: Nat := (x => (x; 1)) 2

def sequenceGivenLambda: Nat := (run => (run (); 1)) (u => 2)

def two (u: ()): Nat := 2

def sequenceGivenFunction: Nat := (run => (run (); 1)) two

test "sequence in place" := sequenceInPlace + sequenceGivenLambda + sequenceGivenFunction == 3

-- A line that performs makes the call perform.
def sequenceParses (t: Text): {Fail} Nat := (x => (parse x; 1)) t

test "sequence in place performs" := Fail.toOption (() => sequenceParses "2") == None
