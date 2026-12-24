-- The rule: a call runs where it is written, whether its function is a name or worked out by an expression. A call whose function is worked out (by an `if`, a `match`, a field of a tuple, or piped into one of those) performs when what it returns is a computation, as a call of a named function does: as a line of a block, as a `let`'s value (once, where the `let` is), as the last line, in a handler's body, a local definition, a `match` arm, a sequence and a test. Each call below prints its tag when it runs; `computed-call-beside-named.sw` has each position beside the same call by name.
import Std (Fail, IO, Nat, Text)

def shout (tag: Text): {IO} Nat :=
  IO.print "ran ${tag}"
  1

def whisper (tag: Text): {IO} Nat :=
  IO.print "ran ${tag}, quietly"
  2

def failing (reason: Text): {Fail} Nat := Fail.fail reason

def lineIf (c: Nat): {IO} Nat :=
  (if c == 0 then shout else whisper) "line, if"
  0

def lineMatch (c: Nat): {IO} Nat :=
  (match c with
        | 0 => shout
        | _ => whisper) "line, match"
  0

def lineField (c: Nat): {IO} Nat :=
  (shout, c).fst "line, field"
  0

def linePipe (c: Nat): {IO} Nat :=
  "line, pipe" |> (if c == 0 then shout else whisper)
  0

def letUnused (c: Nat): {IO} Nat :=
  let r := (if c == 0 then shout else whisper) "let, unused"
  IO.print "after the let"
  0

def letUsedTwice (c: Nat): {IO} Nat :=
  let r := (if c == 0 then shout else whisper) "let, used twice"
  IO.print "after the let"
  r + r

def lastLine (c: Nat): {IO} Nat := (if c == 0 then shout else whisper) "last line"

def inHandler (c: Nat): {IO} Nat := Fail.orElse 0 (() =>
  (if c == 0 then shout else whisper) "handler"
  Fail.fail "stop")

def inLocal (c: Nat): {IO} Nat :=
  def inner (tag: Text): {IO} Nat :=
    (if c == 0 then shout else whisper) tag
    0
  inner "local definition"

def inArm (c: Nat): {IO} Nat := match c with
  | 0 => 0
  | _ =>
    (if c == 1 then shout else whisper) "match arm"
    0

def inSequence (c: Nat): {IO} Nat := ((if c == 0 then shout else whisper) "sequence"; 0)

test "a computed call that fails ends the block" :=
  Fail.orElse 7 (() =>
    (if 0 == 0 then failing else failing) "stop"
    3)
    == 7

def main(): {IO} () :=
  IO.print "${lineIf 0} ${lineIf 1} ${lineMatch 0} ${lineField 0} ${linePipe 1}"
  IO.print "${letUnused 0} ${letUsedTwice 0} ${lastLine 1}"
  IO.print "${inHandler 0} ${inLocal 0} ${inArm 1} ${inSequence 0}"
