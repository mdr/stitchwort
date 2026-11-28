-- A dot call whose receiver's type the declarations make plain means that
-- type's method or field only, so it isn't grouped with every declaration of
-- the same short name (SW-4989). Each section below has a `T.f` whose body
-- calls `.f` on another type's value, a theorem whose statement mentions
-- `T.f`, and a `U.f` that uses the theorem: were the call grouped with
-- `U.f`, the theorem would be in the group whose function its statement
-- mentions (`E-MUTUAL-SIGNATURE`).
import Std (Nat)

type Cells = | Done | Cell (value: Nat) (rest: Unit → Cells)

-- A constructor pattern's argument, applied: `rest ()` is a `Cells`.
def Cells.map (c: Cells) (f: Nat → Nat): Cells := match c with
  | Done => Done
  | Cell x rest => Cell (f x) (u => (rest ()).map f)

theorem Cells.mapDone ∀ (f: Nat → Nat): Cells.map Done f = Done := byComputing

type Stream = { cells: Unit → Cells }

def Stream.map (s: Stream) (f: Nat → Nat): Stream :=
  let done := Cells.mapDone f
  { cells = u => Cells.map (s.cells ()) f }

-- A method's result: `c.tail` is a `Cells`, as `Cells.tail` says.
def Cells.tail (c: Cells): Cells := match c with
  | Done => Done
  | Cell x rest => rest ()

def Cells.drop (c: Cells) (k: Nat): Cells := match k with
  | Zero => c
  | Succ j => c.tail.drop j

theorem Cells.dropDone: Cells.drop Done 2 = Done := byComputing

def Stream.drop (s: Stream) (k: Nat): Stream :=
  let done := Cells.dropDone
  { cells = u => Cells.drop (s.cells ()) k }

-- A record's field, applied: `s.cells ()` is a `Cells`; and a typed
-- parameter, applied: `g ()` is one too.
def Cells.size (c: Cells) (fuel: Nat): Nat := match fuel with
  | Zero => 0
  | Succ j =>
    match c with
      | Done => 0
      | Cell x rest => Succ (Cells.size (rest ()) j)

def Stream.size (s: Stream) (fuel: Nat): Nat := (s.cells ()).size fuel

def Stream.sizeVia (s: Stream) (fuel: Nat): Nat := ((g: Unit → Cells) => (g ()).size fuel) s.cells

theorem Stream.sizeEmpty: Stream.size { cells = u => Done } 3 = Stream.sizeVia { cells = u => Done } 3 := byComputing

type Box = { stream: Stream }

-- Two fields in a row: `b.stream.cells ()` is a `Cells`.
def Box.size (b: Box) (fuel: Nat): Nat :=
  let same := Stream.sizeEmpty
  (b.stream.cells ()).size fuel

-- A definition's result: `Stream.first s` is a `Cells`, as `Stream.first`
-- says.
def Stream.first (s: Stream): Cells := s.cells ()

def Cells.count (c: Cells) (fuel: Nat): Nat := c.size fuel

def Stream.count (s: Stream) (fuel: Nat): Nat := (Stream.first s).count fuel

theorem Stream.countEmpty: Stream.count { cells = u => Done } 3 = 0 := byComputing

def Box.count (b: Box) (fuel: Nat): Nat :=
  let none := Stream.countEmpty
  b.stream.size fuel

test "map" := ((Cell 1 (u => Done)).map (+ 1)).tail.size 5 == 0
test "drop" := (Cell 1 (u => Cell 2 (u => Done))).drop 1 |> (c => c.size 5) == 1
test "box" := Box.size { stream = { cells = u => Cell 1 (u => Done) } } 5 == 1
