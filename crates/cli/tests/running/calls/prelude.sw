import Std (Emit, Fail, IO, List, Nat, Option, Pair, Text)

-- What the calls of ways.txt and the places of places.txt use: each way emits
-- `call` once and gives 14.
ability Roll where
  roll: Nat → {Roll} Nat

type Box = { note: Nat }

type Held = { act: Nat → {Emit Text} Nat, make: Nat → Nat → {Emit Text} Nat }

type Slot (a: Type) = { inside: a }

def Step: Type := Nat → {Emit Text} Nat

type Wrap = | MkWrap (left: Nat) (right: Nat)

type Both = { left: Nat, right: Nat }

def Wrap.sum (wrap: Wrap): Nat := match wrap with | MkWrap left right => left + right

def Both.sum (both: Both): Nat := both.left + both.right

def whole (by n: Nat): {Emit Text} Nat :=
  Emit.emit "call"
  n * by + 2

def staged (by: Nat): Nat → {Emit Text} Nat := n => whole by n

def wholeOr (by n: Nat) (plus: Nat := 2): {Emit Text} Nat :=
  Emit.emit "call"
  n * by + plus

def stagedOr (by: Nat) (plus: Nat := 2): Nat → {Emit Text} Nat := n => wholeOr by n (plus := plus)

def early (by: Nat): {Emit Text} (Nat → Nat) :=
  Emit.emit "call"
  n => n * by + 2

def earlyOr (by: Nat) (plus: Nat := 2): {Emit Text} (Nat → Nat) :=
  Emit.emit "call"
  n => n * by + plus

def now (): {Emit Text} Nat := whole 3 4

def still: {Emit Text} Nat := whole 3 4

def chosen (quiet: Bool): Nat → Nat → {Emit Text} Nat := if quiet then whole else staged

def stepper (by: Nat): Step := whole by

def stepperOr (by: Nat) (plus: Nat := 2): Step := wholeOr by (plus := plus)

def nowOr (by: Nat := 3): {Emit Text} Nat := whole by 4

def four (): {Emit Text} Nat :=
  Emit.emit "argument"
  4

def same (x: a): a := x

def withAny (f: Nat → {e} Nat) (n: Nat): {e} Nat := f n

def withAnyOr (f: Nat → {e} Nat) (n: Nat) (plus: Nat := 0): {e} Nat := f n + plus

def stagedAnyOr (f: Nat → {e} Nat) (plus: Nat := 0): Nat → {e} Nat := n => f n + plus

def thunked (body: () → {e} a): {e} a := body ()

def Box.whole (box: Box) (by n: Nat): {Emit Text} Nat := whole by (n * box.note)

def Box.staged (box: Box) (by: Nat): Nat → {Emit Text} Nat := n => whole by (n * box.note)

def Box.wholeOr (box: Box) (by n: Nat) (plus: Nat := 2): {Emit Text} Nat := wholeOr by (n * box.note) (plus := plus)

def Box.stagedOr (box: Box) (by: Nat) (plus: Nat := 2): Nat → {Emit Text} Nat := n =>
  wholeOr by (n * box.note) (plus := plus)

def Box.early (box: Box) (by: Nat): {Emit Text} (Nat → Nat) := early (by * box.note)

def Box.earlyOr (box: Box) (by: Nat) (plus: Nat := 2): {Emit Text} (Nat → Nat) := earlyOr (by * box.note) (plus := plus)

def Box.now (box: Box): {Emit Text} Nat := whole 3 (4 * box.note)

def Box.nowOr (box: Box) (by: Nat := 3): {Emit Text} Nat := whole by (4 * box.note)

def Box.act (box: Box): Step := whole (3 * box.note)

def Box.withAny (box: Box) (f: Nat → {e} Nat) (n: Nat): {e} Nat := f (n * box.note)

def Box.stagedAnyOr (box: Box) (f: Nat → {e} Nat) (plus: Nat := 0): Nat → {e} Nat := n => f (n * box.note) + plus

interface Caller (a: Type) = { callOn: a → Nat → {Emit Text} Nat }

instance Box.instCaller: Caller Box := { callOn = box n => whole 3 (n * box.note) }

def after (): {Emit Text} Nat :=
  Emit.emit "after"
  1

def noted (a b: Nat): {Emit Text} Nat :=
  Emit.emit "noted"
  a + b

def add (a b: Nat): Nat := a + b

def addOr (a: Nat) (b: Nat := 1): Nat := a + b

def first (x: a) (y: b): a := x

def box: Box := { note = 1 }

def slot: Slot (Nat → {Emit Text} Nat) := { inside = whole 3 }

def boxes: List Box := [box]

def held: Held := { act = whole 3, make = whole }
