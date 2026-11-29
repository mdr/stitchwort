-- `named-arguments` needs two literals the callee takes as `Nat`, `Int`
-- or `Bool`, in a program: one literal, an argument that is a name or a
-- sum, a constructor's fields, a method call, and anything in a proof are
-- left alone, and so is a call whose `True` is this file's own, and a call
-- of a helper whose body only builds a value from its parameters (`place`,
-- `segment`), which is a shorthand for writing coordinates.
import Std (Bool, List, Nat)

def window (items: List Nat) (atLeast atMost: Nat): Nat := items.length + atLeast + atMost

def one (items: List Nat): Nat := window items 1 (items.length + 2)

def names (items: List Nat) (n: Nat): Nat := window items n 3

type Point = | Make (x: Nat) (y: Nat)

def origin: Point := Make 0 0

theorem windowZero ∀ (items: List Nat): window items 0 0 = items.length := byComputing

type Verdict = | True | False

def pick (first second: Verdict): Nat := 0

def picked: Nat := pick True False

def place (x y: Nat): Point := Make x y

def placed: Point := place 3 4

type Segment = | Between (from: Point) (to: Point)

def segment (x1 y1 x2 y2: Nat): Segment := Between (place x1 y1) (place x2 y2)

def drawn: Segment := segment 0 0 5 5
