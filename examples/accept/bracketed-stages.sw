-- A method section or a lambda called in place inside brackets, which performs
-- before it gives the function that the brackets are applied to: it is run and
-- its result given the rest, as without the outer brackets (SW-9136).
import Std (Fail, Nat)

type Box = { note: Nat }

def Box.checked (box: Box): {Fail} (Nat → Nat) := if box.note > 5 then Fail.fail "large" else n => n * 10 + box.note
def Box.with (box: Box) (f: Nat → {e} Nat): {e} (Nat → Nat) :=
  let n := f box.note
  m => m * 10 + n

def section (box: Box): {Fail} Nat := ((.checked) box) 4
def lambda (box: Box): {Fail} Nat := ((b => b.checked) box) 4
def twiceInBrackets (box: Box): {Fail} Nat := (((.checked) box)) 4
def both (box: Box): {Fail} Nat := ((.checked) box) 3 + ((b => b.checked) box) 4

-- What performs nothing is a call as before.
def pureSection (box: Box): Nat := ((.with (n => n)) box) 4
def pureLambda (n: Nat): Nat := ((a => b => a + b) n) 3

test "stages" :=
  Fail.orElse [] (() => [section { note = 2 }, lambda { note = 2 }, twiceInBrackets { note = 2 }, both { note = 2 }])
    == [42, 42, 42, 74]
test "a stage fails" := Fail.orElse 7 (() => section { note = 9 }) == 7
test "the lambda's stage fails" := Fail.orElse 7 (() => lambda { note = 9 }) == 7
test "pure" := pureSection { note = 2 } + pureLambda 4 == 49
