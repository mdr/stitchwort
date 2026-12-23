import Std (Fail, IO, List, Nat, State)
def spin (i n: Nat): {State Nat, Partial} Nat :=
  if i == n then State.get () else (State.modify (a => (a + i) % 1009); spin (i + 1) n)
def counted (prog: () → {State Nat | e} Nat): {e} Nat :=
  let (st, x) := State.run 0 prog
  st * 1000 + x
def top (n: Nat): {Partial} Nat := (let (st, x) := State.run 0 (() => spin 0 n); st * 1000 + x)
def main(): {IO, Fail, Partial} () := match IO.args() with
  | [t] => IO.print "${top (Fail.need t.toNat "n")}"
  | _ => Fail.fail "usage"
