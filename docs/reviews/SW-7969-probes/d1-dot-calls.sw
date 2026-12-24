-- (d) Method calls that are whole calls (a trailing default left out) and ones that really are partial.
import Std (Fail, IO, List, Nat)

type Box = { n: Nat }

def Box.twice (box: Box) (body: () → {Fail} Nat) (tries: Nat := 3): {Fail} (Nat, Box) :=
  if tries == 0 then Fail.fail "no tries" else (body () * 2, { n = box.n + tries })

def Box.bump (box: Box) (by: Nat := 1): {Fail} Box := if by == 0 then Fail.fail "no bump" else { n = box.n + by }

-- A default in the middle, then a required parameter.
def Box.mid (box: Box) (scale: Nat := 2) (body: () → {Fail} Nat): {Fail} Nat := box.n + scale * body ()

-- The result is itself a function that returns a computation.
def Box.staged (box: Box) (first: Nat := 1): {Fail} (Nat → {Fail} Nat) :=
  if first == 0 then Fail.fail "zero" else (m: Nat) => if m == 0 then Fail.fail "m" else box.n + first + m

-- No defaults at all: unchanged by the fix.
def Box.plain (box: Box) (body: () → {Fail} Nat): {Fail} Nat := box.n + body ()

def seven(): {Fail} Nat := 7

-- Really partial: the required argument is missing, so these are values.
def partialValue (box: Box): (() → {Fail} Nat) → {Fail} (Nat, Box) := box.twice

def partialPlain (box: Box): (() → {Fail} Nat) → {Fail} Nat := box.plain

def partialMid (box: Box): (() → {Fail} Nat) → {Fail} Nat := box.mid

def partialMidNamed (box: Box): (() → {Fail} Nat) → {Fail} Nat := box.mid (scale := 5)

def mapped (boxes: List Box): {Fail} List Nat := boxes.map (b => (b.twice seven).fst)

def methodValues (boxes: List Box): List ((() → {Fail} Nat) → {Fail} Nat) := boxes.map (.plain) ++ boxes.map (.mid)

def useValues (boxes: List Box): {Fail} List Nat := (methodValues boxes).map (g => g seven)

def whole (box: Box): {Fail} Nat :=
  let (doubled, after) := box.twice seven
  let { n } := after.bump
  let m := box.mid seven
  let m5 := box.mid seven (scale := 5)
  let stage := box.staged
  let late := box.staged (first := 2)
  doubled + n + m + m5 + stage 1 + late 1 + (box |> .bump |> .n) + (box |> .twice seven |> .fst)

def run (f: Box → {Fail} Nat): Nat := Fail.orElse 0 (() => f { n = 10 })

def runList (f: List Box → {Fail} List Nat): List Nat := Fail.orElse [] (() => f [{ n = 1 }, { n = 2 }])

test "partial values" :=
  Fail.orElse 0 (() =>
    (partialValue { n = 1 } seven).fst
      + partialPlain { n = 1 } seven
      + partialMid { n = 1 } seven
      + partialMidNamed { n = 1 } seven)
    == 14 + 8 + 15 + 36
test "mapped" := runList mapped == [14, 14] ∧ runList useValues == [8, 9, 15, 16]
test "whole" := run whole == 14 + 14 + 24 + 45 + 12 + 13 + 11 + 14

def main(): {IO} () := IO.print "${run whole} ${runList mapped} ${runList useValues}"
