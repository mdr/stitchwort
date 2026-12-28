-- A partial definition's recursive call may leave out an argument with a
-- default value, as any other call may (SW-8982).
type Box = { n: Nat }

def Box.size (box: Box) (extra: Nat := 2): {Partial} Nat := if box.n == 0 then extra else Box.size { n = 0 }

test "left out, whatever the first call gave" := Box.size { n = 5 } (extra := 9) == 2

def Box.sum (box: Box) (step: Nat := 1) (from: Nat := box.n + step): {Partial} Nat :=
  if box.n < step then from else step + Box.sum { n = box.n - step } (step := step)

-- One that uses the parameters before it.
test "the default of the last call" := Box.sum { n = 3 } == 4

-- In a group, and by name.
def Box.odd (box: Box) (answer: Bool := False): {Partial} Bool :=
  if box.n == 0 then answer else Box.even { n = box.n - 1 }

def Box.even (box: Box) (answer: Bool := True): {Partial} Bool :=
  if box.n == 0 then answer else Box.odd { n = box.n - 1 } (answer := False)

test "three is odd" := Box.odd { n = 3 }

-- Within its own definition the argument may also be given by position, or
-- the call kept as a function that takes it.
def Box.last (box: Box) (extra: Nat := 2): {Partial} Nat :=
  let next := Box.last { n = 0 }
  if box.n == 0 then extra
  else if box.n == 1 then next (extra + 1)
  else Box.last { n = 1 } extra

test "by position" := Box.last { n = 5 } == 3
