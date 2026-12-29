-- A call that performs what its callback does before it gives a function is run
-- and its result given the rest, also as a method and as a section called in
-- place (SW-9128).
import Std (Fail, Nat)

type Box = { note: Nat }

def Box.with (box: Box) (f: Nat → {e} Nat): {e} (Nat → Nat) :=
  let n := f box.note
  m => m * 10 + n
def Box.each (box: Box) (f: Nat → {e} Nat): {e} Nat := f box.note
def Box.checked (box: Box): {Fail} (Nat → Nat) := if box.note > 5 then Fail.fail "large" else n => n * 10 + box.note

def small (n: Nat): {Fail} Nat := if n > 3 then Fail.fail "large" else n

def byName (box: Box): {Fail} Nat := Box.with box (n => small n) 4
def byDot (box: Box): {Fail} Nat := box.with (n => small n) 4
def passed (box: Box): {Fail} Nat := box.with small 4
def bracketed (box: Box): {Fail} Nat := (box.with (n => small n)) 4
def section (box: Box): {Fail} Nat := (.each (n => small n)) box
def sectionFails (box: Box): {Fail} Nat := (.each (n => Fail.fail "no")) box
def sectionStages (box: Box): {Fail} Nat := (.checked) box 4
def sectionBoth (box: Box): {Fail} Nat := (.with (n => small n)) box 4
def lambdaStages (box: Box): {Fail} Nat := (b => b.checked) box 4

-- With a callback that performs nothing, neither does the call.
def pureDot (box: Box): Nat := box.with (n => n) 4
def pureSection (box: Box): Nat := (.each (n => n)) box

test "stages" :=
  Fail.orElse [] (() =>
    [
      byName { note = 2 },
      byDot { note = 2 },
      passed { note = 2 },
      bracketed { note = 2 },
      section { note = 2 },
      sectionStages { note = 2 },
      sectionBoth { note = 2 },
      lambdaStages { note = 2 }
    ])
    == [42, 42, 42, 42, 2, 42, 42, 42]
test "the callback fails" := Fail.orElse 7 (() => byDot { note = 9 }) == 7
test "the section's callback fails" := Fail.orElse 7 (() => sectionFails { note = 2 }) == 7
test "the section's stage fails" := Fail.orElse 7 (() => sectionStages { note = 9 }) == 7
test "pure" := pureDot { note = 2 } + pureSection { note = 2 } == 44

theorem byDotIs ∀ (box: Box): Fail.toResult (() => byDot box) = Fail.toResult (() => byName box) := byComputing
