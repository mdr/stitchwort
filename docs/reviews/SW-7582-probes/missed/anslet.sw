import Std (Fail, IO, List, Nat)
ability Tick where
  tick: Nat → {Tick} Nat
def spin (i n x: Nat): {Tick, Partial} Nat := if i == n then x else spin (i + 1) n (Tick.tick x % 1009)
def top (n: Nat): {Partial} Nat :=
  let go: Nat → {Partial} Nat :=
    handle spin 0 n 0 with
      | return x => st => x * 10 + st
      | Tick.tick m, k => st => (let v := m + st; k v (st + 1))
  go 2
def main(): {IO, Fail, Partial} () := match IO.args() with
  | [t] => IO.print "${top (Fail.need t.toNat "n")}"
  | _ => Fail.fail "usage"
