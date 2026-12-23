import Std (Fail, IO, List, Nat, Text)

--| `b` to the `e` by squaring, `fuel` at least the bits of `e`.
def fastPow: (fuel: Nat) → (b: Nat) → (e: Nat) → Nat
  | Zero, _, _ => 1
  | Succ fuel, b, e =>
    if e == 0 then 1
    else
      let half := fastPow fuel (b * b) (e / 2)
      if e % 2 == 1 then half * b else half

def once (op: Text) (n m u: Nat): Nat :=
  if op == "mul" then n * m % 2
  else if op == "div" then u / n % 2
  else if op == "mod" then u % n % 2
  else if op == "str" then n.toText.length
  else n % 2

def loop (op: Text) (n m u: Nat): (i: Nat) → (sum: Nat) → Nat
  | Zero, sum => sum
  | Succ i, sum => loop op n m u i (sum + once op (n + i) (m + i) (u + i))

def main(): {IO, Fail} () := match IO.args() with
  | [op, k, r] =>
    let bits := Fail.need k.toNat "number"
    let reps := Fail.need r.toNat "number"
    let n := fastPow bits 3 (bits * 100 / 158)
    let m := fastPow bits 5 (bits * 100 / 232)
    let u := fastPow bits 7 (bits * 200 / 281)
    IO.print "${loop op n m u reps 0}"
  | _ => Fail.fail "op k reps"
