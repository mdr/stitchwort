import Std (Fail, IO, List, Nat, State)
def spin (i n k: Nat): {State Nat, Partial} () :=
  if i == n then ()
  else
    [i, i + 1].forEach (j => State.modify (a => (a + j * 3) % 1009))
    spin (i + 1) n k
def top (n: Nat): {Partial} Nat := State.exec 0 (() => spin 0 n 3)
def main(): {IO, Fail, Partial} () := match IO.args() with
  | [t] => IO.print "${top (Fail.need t.toNat "n")}"
  | _ => Fail.fail "usage"
