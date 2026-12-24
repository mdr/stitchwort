-- The rule: a call runs where it is written, whether its function is a name or worked out by an expression. Each position below is written twice, once calling `shout` by name and once calling `(if c == 0 then shout else whisper)`, which is `shout` when `c` is 0; `main` runs each pair, and the two print the same. To keep such a call for later, wrap it in a function: `kept` below runs nothing until `later()` is called.
import Std (IO, Nat, Text)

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
