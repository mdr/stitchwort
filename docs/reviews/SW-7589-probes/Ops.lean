def once (op : String) (n m u : Nat) : Nat := match op with
 | "mul" => (n * m) % 2 | "div" => (u / n) % 2 | "mod" => (u % n) % 2 | "log2" => n.log2 | "gcd" => n.gcd m | "xor" => (n ^^^ m) % 2 | "and" => (n &&& m) % 2 | "shr" => (n >>> 5000) % 2 | "bit" => if n.testBit 77 then 1 else 0 | "sqrt" => 0 | "str" => (toString n).length | "pow" => (3 ^ m.log2) % 2 | _ => n % 2
def main (a : List String) : IO Unit := do
  let bits := a[1]!.toNat!; let reps := a[2]!.toNat!
  let n := 3 ^ (bits * 100 / 158); let m := 5 ^ (bits * 100 / 232); let u := 7 ^ (bits * 200 / 281)
  let mut s := 0
  for i in [0:reps] do s := s + once a[0]! (n + i) (m + i) (u + i)
  IO.println s
