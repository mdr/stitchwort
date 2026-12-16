-- A parameter the callee never reads gets nothing at run time, so passing a
-- variable, or a field of a record, for it isn't a use: the `push` changes
-- the array in place and there is no warning (`array-copy-used-later.sw`
-- reads the array again).
import Std (Array, Nat)

type Duo = { left: Array Nat, right: Array Nat }

def ignoring (a b: Array Nat): Nat := a.size

def pushIgnoring (l: Array Nat): Nat := ignoring (l.push 1) l

def walk (n: Nat) (l r: Array Nat): Nat := match n with
  | Zero => l.size
  | Succ j =>
    let o := { left = l, right = r }
    walk j (o.left.push 1) o.left

def main(): {IO} () :=
  IO.print
    (if pushIgnoring (Array.replicate 4 0) + walk 3 (Array.replicate 4 0) (Array.replicate 4 0) = 12 then "ok"
     else "wrong")
