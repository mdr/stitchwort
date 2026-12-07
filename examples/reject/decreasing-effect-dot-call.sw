-- expect-error: E-DECREASING
-- A recursive call in dot form, in a function with an ability, whose
-- receiver isn't smaller: the message is the measure's, as for the prefix
-- form, not one about how the call is written.
import Std (Fail, Nat, Set)

type Maze = { unvisited: Set Nat }

def Maze.steps (maze: Maze) (n: Nat): {Fail} Nat
    decreasing maze.unvisited.size
:=
  if n ∈ maze.unvisited then
    let a := maze.steps (n + 1)
    a + 1
  else Fail.fail "no way out"
