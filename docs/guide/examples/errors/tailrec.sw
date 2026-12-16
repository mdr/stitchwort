import Std (List, Nat)

@[tailrec]
def total: List Nat → Nat
  | [] => 0
  | [x, ..xs] => x + total xs
