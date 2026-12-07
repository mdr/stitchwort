-- `decreasing` in a function with an ability: recursive calls in sequence,
-- each inside the continuation of the one before (`Effect.bindCong`), a
-- proof passed by name, a call in dot form, and a cache threaded through
-- the calls.
import Std (Fail, IO, Map, Nat, Option, Set)

-- Two recursive calls one after the other.
def walk (unvisited: Set Nat) (n: Nat): {Fail} Nat
    decreasing unvisited.size
:=
  if present: n ∈ unvisited then
    let fewer := Set.removeSmaller unvisited n present
    let a := walk (unvisited.remove n) (n + 1)
    let b := walk (unvisited.remove n) (n + 2)
    a + b + 1
  else 0

-- The proof given by name, as in a pure function.
def count (unvisited: Set Nat) (n: Nat): {Fail} Nat
    decreasing unvisited.size
:=
  if present: n ∈ unvisited then
    let rest := count (unvisited.remove n) (n + 1) [decreasing := Set.removeSmaller unvisited n present]
    rest + 1
  else if n > 10 then Fail.fail "ran off the end"
  else 0

type Maze = { unvisited: Set Nat }

-- A recursive call written with a dot.
def Maze.steps (maze: Maze) (n: Nat): {Fail} Nat
    decreasing maze.unvisited.size
:=
  if present: n ∈ maze.unvisited then
    let fewer := Set.removeSmaller maze.unvisited n present
    let next: Maze := { unvisited = maze.unvisited.remove n }
    let a := next.steps (n + 1)
    a + 1
  else 0

-- A cache threaded through two recursive calls: each returns the cache it
-- grew, and the next call starts from it.
def paths (unvisited: Set Nat) (cache: Map Nat Nat) (n: Nat): {Fail} (Nat, Map Nat Nat)
    decreasing unvisited.size
:=
  match cache.get n with
    | Some known => (known, cache)
    | None =>
      if present: n ∈ unvisited then
        let fewer := Set.removeSmaller unvisited n present
        let (a, afterA) := paths (unvisited.remove n) cache (n + 1)
        let (b, afterB) := paths (unvisited.remove n) afterA (n + 2)
        (a + b, afterB.insert n (a + b))
      else (1, cache)

type Count = | MkCount (n: Nat)

-- A dot call in a match arm, checked against the result type, on a
-- receiver that is a constructor's call.
def Count.down (c: Count): {Fail} Nat
    decreasing c.n
:=
  match c with
    | MkCount Zero => 0
    | MkCount (Succ m) => (MkCount m).down

def main(): {IO, Fail} () :=
  let nodes := Set.fromList [1, 2, 3, 4, 5]
  IO.print
    "${walk nodes 1} ${count nodes 1} ${({ unvisited = nodes }: Maze).steps 1} ${(paths nodes Map.empty 1).fst} ${(MkCount 3).down}"
