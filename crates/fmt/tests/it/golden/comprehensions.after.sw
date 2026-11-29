-- List comprehensions: flat when they fit, else broken at the qualifiers
-- (S41).
def grid (h w: Nat): List (Pair Nat Nat) := [for row in 0 ..< h, column in 0 ..< w => (row, column)]

def some (xs: List (Option Nat)): List Nat := [for some (Some x) in xs, if x > 1 => x]

def neighbours (cells: List Position): List (Pair Position Position) :=
  [ for cell in cells,
        other in cells,
        let gap := other.column - cell.column,
        if cell.row == other.row && gap == 1 =>
    (cell, other) ]

def nested (cells: List Position): Nat :=
  let found :=
    [ for cell in cells,
          other in cells, -- the second cell
          if cell.row == other.row =>
      (cell, other) ]
  found.length

def cells (rows: List Row): List Cell := [for row in rows => ..row.cells]

def wide (rows: List Row): List Cell :=
  [ for row in rows,
        if row.cells.length > 3,
        cell in row.cells,
        let twin := cell.mirroredAcrossTheMiddleOfTheBoard =>
    ..[cell, twin] ]
