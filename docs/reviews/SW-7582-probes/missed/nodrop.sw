import Std (Fail, IO, List, Nat, State)
def spin (i n: Nat): {State Nat, Partial} Nat :=
  if i == n then State.get () else (State.modify (a => (a + i) % 1009); spin (i + 1) n)
def top (n: Nat): {Partial} Nat := State.exec 0 (() => (let r := spin 0 n; State.put r))
def main(): {IO, Fail, Partial} () := match IO.args() with
  | [t] => IO.print "${top (Fail.need t.toNat "n")}"
  | _ => Fail.fail "usage"
