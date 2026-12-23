import Std (Fail, IO, List, Nat, Text)

--| `2 ^ width`, `2 ^ (2 width)`, ... up to `n`, largest first, each with its width.
def powersUp (fuel n width power: Nat) (found: List (Pair Nat Nat)): List (Pair Nat Nat) := match fuel with
  | Zero => found
  | Succ fuel => if n < power then found else powersUp fuel n (width * 2) (power * power) [MkPair width power, ..found]

def bitsBy: (powers: List (Pair Nat Nat)) → (n: Nat) → (sum: Nat) → Nat
  | [], n, sum => sum + Nat.bitLength n
  | [MkPair width power, ..rest], n, sum =>
    if n < power then bitsBy rest n sum else bitsBy rest (n / power) (sum + width)

def fastBits (n: Nat): Nat := bitsBy (powersUp 64 n 64 18446744073709551616 []) n 0

def fastPow: (fuel: Nat) → (b: Nat) → (e: Nat) → Nat
  | Zero, _, _ => 1
  | Succ fuel, b, e =>
    if e == 0 then 1
    else
      let half := fastPow fuel (b * b) (e / 2)
      if e % 2 == 1 then half * b else half

def main(): {IO, Fail} () := match IO.args() with
  | [op, k] =>
    let e := Fail.need k.toNat "number"
    let n := fastPow e 3 e
    IO.print
      "${if op == "fast" then fastBits n else if op == "slow" then Nat.bitLength n else if op == "slowpow" then Nat.pow 3 e % 2 else n % 2}"
  | _ => Fail.fail "op k"
