-- The body of a lambda to the left of `++` may need what is to the right of it, or the type expected of the whole, to know what `p` is. It is then checked with all that is expected of it, so `p.x` may stand for a function that can fail (SW-9072).
import Std (Fail, List, Nat, Option)

type Point = { x: Nat }

def before (fs: List (Point → {Fail} Nat)): List (Point → {Fail} Nat) := [p => p.x] ++ fs

def sum (fs: List (Point → {Fail} Nat)): List (Point → {Fail} Nat) := [p => p.x + 1, q => q.x] ++ fs

def both: List (Point → {Fail} Nat) := [p => p.x] ++ [q => q.x + 1]

def optional (fs: List (Option (Point → {Fail} Nat))): List (Option (Point → {Fail} Nat)) := [Some (p => p.x)] ++ fs
