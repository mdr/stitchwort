import Std (IO, Nat, State)

def spin (i n: Nat): {State Nat, Partial} () := if i == n then () else (State.modify (a => a + i); spin (i + 1) n)

def good (n: Nat): {Partial} Nat :=
  let p: () → {State Nat, Partial} () := () => spin 0 n
  let a := State.exec 0 p
  let b := State.exec 0 p
  a + b

def main(): {IO, Partial} () := IO.print "${good (IO.args().length + 9)}"
