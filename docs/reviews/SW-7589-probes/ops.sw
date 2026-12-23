import Std (Fail, IO, List, Nat, Text)

def report (op: Text) (n m: Nat): Nat :=
  if op == "none" then n % 2 + m % 2
  else if op == "bitLength" then Nat.bitLength n
  else if op == "testBit" then (if Nat.testBit n (Nat.log2 m) then 1 else 0)
  else if op == "shiftRight" then Nat.shiftRight n 5000 % 2
  else if op == "shiftLeft" then Nat.shiftLeft n 5000 % 2
  else if op == "xor" then Nat.xor n m % 2
  else if op == "and" then Nat.and n m % 2
  else if op == "or" then Nat.or n m % 2
  else if op == "sqrt" then Nat.sqrt n % 2
  else if op == "gcd" then Nat.gcd n m
  else if op == "digits" then (Nat.digits n).length
  else if op == "toText" then n.toText.length
  else if op == "sub" then (n - m) % 2
  else 0

def main(): {IO, Fail} () := match IO.args() with
  | [op, k] =>
    let bits := Fail.need k.toNat "number"
    IO.print "${report op (Nat.pow 3 bits) (Nat.pow 5 (bits * 2 / 3))}"
  | _ => Fail.fail "op k"
