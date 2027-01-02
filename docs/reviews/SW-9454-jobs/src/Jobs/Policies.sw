-- Which job goes next.
namespace Jobs
import Std (List, Nat)

-- The position of the first job that no other beats.
def bestFrom (beats: Job → Job → Bool) (best: Job) (bestAt at: Nat): List Job → Nat
  | [] => bestAt
  | [job, ..more] =>
    if beats job best then bestFrom beats job at (at + 1) more else bestFrom beats best bestAt (at + 1) more

def positionOfBest (beats: Job → Job → Bool): List Job → Nat
  | [] => 0
  | [first, ..more] => bestFrom beats first (bestAt := 0) (at := 1) more

-- The highest priority, then the earliest arrival, then the order of the file.
def byPriority: Policy := time ready => positionOfBest (a b => a.priority > b.priority) ready

-- The shortest job, saying so when it passes others by.
def shortestFirst: Policy := time ready =>
  let position := positionOfBest (a b => a.duration < b.duration) ready
  if position != 0 then say (Remark "shortest first: passing ${position} by")
  position
