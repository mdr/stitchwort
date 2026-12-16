namespace P4
import Std (Array, Nat, Option)

def bump (array: Array Nat): Nat := (array.push 1).size

def onSome (o: Option (Array Nat)): Nat := match o with
  | Some a => bump a + a.size
  | None => 0

theorem onSomeTime: onSome.time (Some (Array.replicate (count := 100) 0)) = 0 := byComputing
