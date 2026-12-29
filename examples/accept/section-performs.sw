-- A method section called in place on a value, whose method performs, is run as
-- the method called on that value is (SW-9121).
import Std (Fail, Nat)

type Box = { note: Nat }
type Shelf = { box: Box }

def Box.opened (box: Box): {Fail} Nat := if box.note == 0 then Fail.fail "empty" else box.note
def Box.checked (box: Box) (by: Nat): {Fail} Nat := if by == 0 then Fail.fail "zero" else box.note + by
def Box.each (box: Box) (f: Nat → {e} Nat): {e} Nat := f box.note

def section (box: Box): {Fail} Nat := (.opened) box
def withArgument (box: Box): {Fail} Nat := (.checked 3) box
def chained (shelf: Shelf): {Fail} Nat := (.box.opened) shelf
def inSum (box: Box): {Fail} Nat := (.opened) box + 1
def inLet (box: Box): {Fail} Nat :=
  let n := (.opened) box
  n + 1
def handled (box: Box): Nat := Fail.orElse 0 (() => (.opened) box)
-- Its callback performs nothing, so it doesn't either.
def pureCallback (box: Box): Nat := (.each (n => n + 1)) box

test "sections" :=
  Fail.orElse [] (() =>
    [
      section { note = 9 },
      withArgument { note = 9 },
      chained { box = { note = 9 } },
      inSum { note = 9 },
      inLet { note = 9 }
    ])
    == [9, 12, 9, 10, 10]
test "a section fails" := Fail.orElse 7 (() => section { note = 0 }) == 7
test "handled" := handled { note = 9 } + handled { note = 0 } == 9
test "a callback" := pureCallback { note = 9 } == 10

theorem handledIs: handled { note = 9 } = 9 := byComputing
