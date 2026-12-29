-- A method section or a lambda called in place whose body performs only once it
-- is given an argument past its own parameters, and one whose callback performs,
-- called in brackets, are run like the call by the function's name (SW-9143).
import Std (Fail, Nat)

type Box = { note: Nat }

def Box.checked (box: Box) (by: Nat): {Fail} Nat := if box.note == 0 then Fail.fail "empty" else box.note + by
def Box.with (box: Box) (f: Nat → {e} Nat): {e} (Nat → Nat) :=
  let n := f box.note
  m => m * 10 + n
def small (n: Nat): {Fail} Nat := if n > 3 then Fail.fail "large" else n

def inThunk (box: Box): Nat := Fail.orElse 0 (() => (.checked) box 4)
def direct (box: Box): {Fail} Nat := (.checked) box 4 + 1
def bracketed (box: Box): {Fail} Nat := ((.checked) box) 4
def lambdaInThunk (box: Box): Nat := Fail.orElse 0 (() => (b => b.checked) box 4)

def ownCallback (box: Box): {Fail} Nat := ((.with (n => small n)) box) 3
def namedFirst (box: Box): {Fail} Nat :=
  let f := (.with (n => small n)) box
  f 3

test "given the rest" := (inThunk { note = 2 }, inThunk { note = 0 }, lambdaInThunk { note = 2 }) == (6, 0, 6)
test "run in place" := Fail.orElse [] (() => [direct { note = 2 }, bracketed { note = 2 }]) == [7, 6]
test "the callback runs" := Fail.orElse [] (() => [ownCallback { note = 2 }, namedFirst { note = 2 }]) == [32, 32]
test "the callback fails" := Fail.orElse 9 (() => ownCallback { note = 5 }) == 9
