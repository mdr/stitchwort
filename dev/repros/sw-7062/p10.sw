namespace P10
import Std (Array, Nat, Option)

def direct (arr: Array Nat): Nat := (arr.push 1).size + arr.size

def lifted (arr: Array Nat) (n: Nat): Nat :=
  let k := n + 1
  match k with
    | 0 => 0
    | _ => (arr.push 1).size + arr.size

def main(): {IO} () := IO.print (lifted (Array.replicate (count := 100) 0) 3).toText
