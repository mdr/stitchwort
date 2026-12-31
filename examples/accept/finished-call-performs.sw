-- `(scaled 3) 4`, where `scaled` has a default that is left out: the brackets
-- finish the call, and what it gives is applied to `4`. If that performs, it
-- runs once, where it is written, as `scaled 3 4` would without the default:
-- in a `let`, on a line of its own, and at the end of a branch (SW-9303).
import Std (Bool, Emit, List, Nat, Text)

type Box = { note: Nat }

def scaled (by: Nat) (plus: Nat := 1): Nat → {Emit Text} Nat := n =>
  Emit.emit "scaled ${n}"
  n * by + plus

def Box.scaled (box: Box) (by: Nat) (plus: Nat := 1): Nat → {Emit Text} Nat := n =>
  Emit.emit "boxed ${n}"
  n * by + plus + box.note

def plain (by: Nat) (plus: Nat := 1): Nat → Nat := n => n * by + plus

def inLet: {Emit Text} Nat :=
  let n := (scaled 3) 4
  Emit.emit "after"
  n + n

def inLetByDot (box: Box): {Emit Text} Nat :=
  let n := (box.scaled 3) 4
  Emit.emit "after"
  n + n

def onALine: {Emit Text} Nat :=
  (scaled 3) 4
  Emit.emit "after"
  1

def onALineByDot (box: Box): {Emit Text} Nat :=
  (box.scaled 3) 4
  Emit.emit "after"
  1

def inABranch (more: Bool): {Emit Text} Nat :=
  let n := if more then (scaled 3) 4 else 7
  Emit.emit "after"
  n + n

def inAnArm (more: Bool): {Emit Text} Nat :=
  let n := match more with
    | True => (scaled 3) 4
    | False => (scaled 3) 5
  Emit.emit "after"
  n + n

def inACallback: {Emit Text} Nat :=
  [1, 2].forEach (k =>
    (scaled 3) k
    Emit.emit "between")
  1

test "a let" := Emit.toList (() => inLet) == (["scaled 4", "after"], 26)
test "a let, by a dot" := Emit.toList (() => inLetByDot { note = 1 }) == (["boxed 4", "after"], 28)
test "a line" := Emit.items (() => onALine) == ["scaled 4", "after"]
test "a line, by a dot" := Emit.items (() => onALineByDot { note = 1 }) == ["boxed 4", "after"]
test "a branch" := Emit.items (() => inABranch True) == ["scaled 4", "after"]
test "an arm" := Emit.items (() => inAnArm False) == ["scaled 5", "after"]
test "a callback" := Emit.items (() => inACallback) == ["scaled 1", "between", "scaled 2", "between"]

-- What says that it performs may be a type synonym, a local definition's type,
-- or the function given.
def Step: Type := Nat → {Emit Text} Nat

def stepper (by: Nat) (plus: Nat := 1): Step := n => (scaled by (plus := plus)) n

def applied (f: Nat → {e} Nat) (plus: Nat := 0): Nat → {e} Nat := n => f n + plus

def bySynonym: {Emit Text} Nat :=
  let n := (stepper 3) 4
  Emit.emit "after"
  n + n

def byLocal: {Emit Text} Nat :=
  def inner (by: Nat) (plus: Nat := 1): Nat → {Emit Text} Nat := scaled by (plus := plus)
  let n := (inner 3) 4
  Emit.emit "after"
  n + n

def byArgument: {Emit Text} Nat :=
  let n := (applied (scaled 3)) 4
  Emit.emit "after"
  n + n

test "a type synonym" := Emit.items (() => bySynonym) == ["scaled 4", "after"]
test "a local definition" := Emit.items (() => byLocal) == ["scaled 4", "after"]
test "a function given" := Emit.items (() => byArgument) == ["scaled 4", "after"]

-- One that performs nothing is a value, as before.
def pureLet: Nat :=
  let n := (plain 3) 4
  n + n

theorem pureLetIs: pureLet = 26 := byComputing
