-- expect-error: E-UNKNOWN-FIELD
-- A field that the type doesn't have is what is told, not that the list to the left of `++` performs less than is expected of it (SW-9072).
import Std (Fail, List, Nat)

type Point = { x: Nat }

def both (n: Nat): List (Point → {Fail} Nat) := [p => p.y] ++ [q => q.x + n]

def second (fs: List (Point → {Fail} Nat)): List (Point → {Fail} Nat) := [p => p.x, q => q.y] ++ fs

def summed (fs: List (Point → {Fail} Nat)): List (Point → {Fail} Nat) := [p => p.y + 1] ++ fs

def chained (fs: List (Point → {Fail} Nat)): List (Point → {Fail} Nat) := [p => p.x] ++ [q => q.y] ++ fs
