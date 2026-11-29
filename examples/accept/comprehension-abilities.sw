-- A comprehension's sources, guards and result may use abilities: they run
-- in loop order, for each element its guards, then what is inside it.
import Std (List, Nat, Text, Fail, Option)
import Std.Text (toNat)

def parseAll (lines: List Text): {Fail} List Nat := [for line in lines => Fail.need line.toNat "bad line"]

-- Fails on a number over 100, keeps the ones under 10.
def small (n: Nat): {Fail} Bool := if n > 100 then Fail.fail "too big" else n < 10

def smallOnes (lines: List Text): {Fail} List Nat := [for n in parseAll lines, if small n => n]

test "all numbers" := Fail.toOption (() => parseAll ["1", "22"]) == Some [1, 22]
test "a bad line fails" := Fail.toOption (() => parseAll ["1", "x"]) == None
test "a guard with an ability" := Fail.toOption (() => smallOnes ["1", "22", "3"]) == Some [1, 3]
test "a guard that fails" := Fail.toOption (() => smallOnes ["1", "222"]) == None
