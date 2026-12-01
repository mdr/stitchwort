-- A pure function passed where a function into a row `{e}` is expected
-- fits any row, so it doesn't decide the row: an argument after it that
-- performs abilities does. Where none does, the row is the empty one.

import Std (Fail)

def compose (g: b → {e} c) (f: a → {e} b): a → {e} c := x => g (f x)

def double (n: Nat): Nat := n * 2

def parse (t: Text): {Fail} Nat := if t == "1" then 1 else Fail.fail "not one"

-- `double` comes first, and `parse` makes the row `{Fail}`.
def doubleParsed (t: Text): {Fail} Nat := compose double parse t

test "pure, then effectful" := Fail.toOption (() => doubleParsed "1") == Some 2
test "pure, then effectful, failing" := Fail.toOption (() => doubleParsed "2") == None

-- The same with a lambda second.
def doubleParsedLambda (t: Text): {Fail} Nat := compose double (x => parse x) t

test "pure, then a lambda" := Fail.toOption (() => doubleParsedLambda "1") == Some 2

-- Both pure: the row is the empty one, and the call is a plain value.
def quadruple (n: Nat): Nat := compose double double n

test "both pure" := quadruple 3 == 12

-- A lambda called where it is written runs its body, abilities and all.
def doubleParsedInPlace (t: Text): {Fail} Nat := (x => double (parse x)) t

test "lambda called in place" := Fail.toOption (() => doubleParsedInPlace "1") == Some 2
test "lambda called in place, failing" := Fail.toOption (() => doubleParsedInPlace "x") == None

def parsedTwice (t: Text): {Fail} Nat := (a b => parse a + parse b) t t

test "curried lambda called in place" := Fail.toOption (() => parsedTwice "1") == Some 2
