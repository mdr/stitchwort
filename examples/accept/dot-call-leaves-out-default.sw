-- A method call that leaves out a trailing parameter with a default is a whole call of a function that performs, as the same call by the function's name is: a tuple pattern can bind its result, and it can be a line of a block or an argument.
import Std (Fail, IO, Nat)

type Box = { n: Nat }

def Box.twice (box: Box) (body: () → {Fail} Nat) (tries: Nat := 3): {Fail} (Nat, Box) :=
  if tries == 0 then Fail.fail "no tries" else (body () * 2, { n = box.n + tries })

def Box.bump (box: Box) (by: Nat := 1): {Fail} Box := if by == 0 then Fail.fail "no bump" else { n = box.n + by }

def seven(): {Fail} Nat := 7

def byName (box: Box): {Fail} Nat :=
  let (doubled, after) := Box.twice box seven
  doubled + after.n

def byDot (box: Box): {Fail} Nat :=
  let (doubled, after) := box.twice seven
  doubled + after.n

def byDotGiven (box: Box): {Fail} Nat :=
  let (doubled, after) := box.twice seven (tries := 5)
  doubled + after.n

def byDotWhole (box: Box): {Fail} Nat :=
  let pair := box.twice seven
  pair.fst + pair.snd.n

def noArguments (box: Box): {Fail} Nat :=
  let { n } := box.bump
  n

def asArgument (box: Box): {Fail} Nat := Box.n box.bump + 1

def run (f: Box → {Fail} Nat): Nat := Fail.orElse 0 (() => f { n = 10 })

test "by name" := run byName == 27
test "by dot" := run byDot == 27
test "by dot, given" := run byDotGiven == 29
test "by dot, not opened" := run byDotWhole == 27
test "no arguments" := run noArguments == 11
test "as an argument" := run asArgument == 12

def main(): {IO} () :=
  IO.print "${run byName} ${run byDot} ${run byDotGiven} ${run byDotWhole} ${run noArguments} ${run asArgument}"
