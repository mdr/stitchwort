-- A call whose function is worked out by an expression runs where it is written, as a call by name does, when it is a line of a block, a `let`'s value (with a type or without) or the last line. Each position below is written twice, once calling `shout` by name and once calling `(if c == 0 then shout else whisper)`, which is `shout` when `c` is 0, or taking `shout` out of `table` with a method or a generic function; `main` runs each pair, and the two print the same. To keep such a call for later, wrap it in a function: `kept` below runs nothing until `later()` is called. Callbacks and branches are in `computed-call-in-callback.sw`; arguments, operands and scrutinees, where only some such calls run, are in `computed-call-in-value-place.sw`.
import Std (IO, Nat, Option, Text)

def shout (tag: Text): {IO} Nat :=
  IO.print "ran ${tag}"
  1

def whisper (tag: Text): {IO} Nat :=
  IO.print "ran ${tag}, quietly"
  2

def lineNamed (c: Nat): {IO} Nat :=
  shout "a line"
  0

def lineComputed (c: Nat): {IO} Nat :=
  (if c == 0 then shout else whisper) "a line"
  0

def letNamed (c: Nat): {IO} Nat :=
  let r := shout "a let"
  IO.print "after the let"
  r + r

def letComputed (c: Nat): {IO} Nat :=
  let r := (if c == 0 then shout else whisper) "a let"
  IO.print "after the let"
  r + r

def typedLetNamed (c: Nat): {IO} Nat :=
  let r: Nat := shout "a let with a type"
  IO.print "after the let"
  r + r

def typedLetComputed (c: Nat): {IO} Nat :=
  let r: Nat := (if c == 0 then shout else whisper) "a let with a type"
  IO.print "after the let"
  r + r

def lastNamed (c: Nat): {IO} Nat :=
  IO.print "before the last line"
  shout "the last line"

def lastComputed (c: Nat): {IO} Nat :=
  IO.print "before the last line"
  (if c == 0 then shout else whisper) "the last line"

def keptNamed (c: Nat): {IO} Nat :=
  let later := () => shout "a kept call"
  IO.print "nothing has run yet"
  later()

def keptComputed (c: Nat): {IO} Nat :=
  let later := () => (if c == 0 then shout else whisper) "a kept call"
  IO.print "nothing has run yet"
  later()

def table: Option (Text → {IO} Nat) := Some shout

def pickOr (found: Option a) (fallback: a): a := match found with
  | Some value => value
  | None => fallback

def tableNamed (c: Nat): {IO} Nat :=
  shout "a line, from a table"
  let byMethod := shout "a let, from a table"
  let byFunction := shout "a let, picked"
  let typed: Nat := shout "a let with a type, picked"
  shout "a last line, from a table"

def tableComputed (c: Nat): {IO} Nat :=
  table.getOr whisper "a line, from a table"
  let byMethod := table.getOr whisper "a let, from a table"
  let byFunction := pickOr table whisper "a let, picked"
  let typed: Nat := pickOr table whisper "a let with a type, picked"
  table.getOr whisper "a last line, from a table"

def main(): {IO} () :=
  IO.print "${lineNamed 0}"
  IO.print "${lineComputed 0}"
  IO.print "${letNamed 0}"
  IO.print "${letComputed 0}"
  IO.print "${typedLetNamed 0}"
  IO.print "${typedLetComputed 0}"
  IO.print "${lastNamed 0}"
  IO.print "${lastComputed 0}"
  IO.print "${keptNamed 0}"
  IO.print "${keptComputed 0}"
  IO.print "${tableNamed 0}"
  IO.print "${tableComputed 0}"
