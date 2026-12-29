-- A call whose function is in brackets, in a function that may fail: a lambda
-- whose body performs takes its parameters' types from its arguments, and a
-- function that performs before it returns another is run, then the other is
-- applied (SW-9116).
import Std (Fail, Nat)

type Box = { note: Nat }

def Box.opened (box: Box): {Fail} Nat := if box.note == 0 then Fail.fail "empty" else box.note

-- As `((b: Box) => b.opened) box`.
def lambda (box: Box): {Fail} Nat := (b => b.opened) box
def lambdaLet (box: Box): {Fail} Nat :=
  let n := (b => b.opened + 1) box
  n + 1
def lambdaTwo (box: Box): {Fail} Nat := (b k => b.opened + k) box 3
def lambdaInside (box: Box): {Fail} Nat := (a => (b => b.opened + a.opened) box) box

test "lambdas" :=
  Fail.orElse [] (() =>
    [lambda { note = 10 }, lambdaLet { note = 10 }, lambdaTwo { note = 10 }, lambdaInside { note = 10 }])
    == [10, 12, 13, 20]
test "a lambda fails" := Fail.orElse 7 (() => lambda { note = 0 }) == 7

def Box.plain (box: Box) (by: Nat): {Fail} (Nat → Nat) :=
  if box.note == 0 then Fail.fail "empty" else n => n * 100 + by * 10 + box.note
def Box.staged (box: Box) (by: Nat) (plus: Nat := 1): {Fail} (Nat → Nat) :=
  if box.note == 0 then Fail.fail "empty" else n => n * 100 + by * 10 + plus
def Box.both (box: Box) (by: Nat) (plus: Nat := 1): {Fail} (Nat → {Fail} Nat) :=
  if box.note == 0 then Fail.fail "empty" else n => if n == 0 then Fail.fail "zero" else n * 100 + by * 10 + plus

def plainName (box: Box): {Fail} Nat := (Box.plain box 3) 4
def plainDot (box: Box): {Fail} Nat := (box.plain 3) 4
def stagedName (box: Box): {Fail} Nat := (Box.staged box 3) 4
def stagedDot (box: Box): {Fail} Nat := (box.staged 3) 4
def stagedLet (box: Box): {Fail} Nat :=
  let n := ((Box.staged box 3)) 4
  n + 1
def bothDot (box: Box) (n: Nat): {Fail} Nat := (box.both 3) n

test "staged" :=
  Fail.orElse [] (() =>
    [
      plainName { note = 9 },
      plainDot { note = 9 },
      stagedName { note = 9 },
      stagedDot { note = 9 },
      stagedLet { note = 9 },
      bothDot { note = 9 } 4
    ])
    == [439, 439, 431, 431, 432, 431]
test "the first stage fails" := Fail.orElse 7 (() => stagedName { note = 0 }) == 7
test "the second stage fails" := Fail.orElse 7 (() => bothDot { note = 9 } 0) == 7

def handled (box: Box): Nat := Fail.orElse 0 (() => (box.staged 3) 4)

theorem handledIs: handled { note = 9 } = 431 := byComputing
