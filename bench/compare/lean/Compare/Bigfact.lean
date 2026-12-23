-- N! (default 400000) by a product tree, so that the large multiplications are
-- between numbers of like size, then the sum of its decimal digits. The
-- argument is N.
--
-- Idioms: structural splitting with `termination_by`
-- (lean-lang.org/doc/reference/latest/, "Recursive Definitions"), `Nat` as the
-- arbitrary-precision number ("Natural Numbers"), and `partial def` ("Partial
-- and Unsafe Definitions"). `toString n` on a large `Nat` divides by ten once
-- per digit (`Nat.toDigits` in `Init/Data/Repr.lean`), so the digits are taken
-- by splitting instead, which is over 50 times faster at the default size.

/-- The product of the `count` numbers from `low`. -/
def product (low count : Nat) : Nat :=
  if _h0 : count = 0 then 1
  else if _h1 : count = 1 then low
  else
    let half := count / 2
    product low half * product (low + half) (count - half)
termination_by count

/-- The sum of `n`'s decimal digits, splitting it by a power of ten about half
its length until single digits are left. -/
partial def digitSum (n : Nat) : Nat :=
  if n < 10 then n
  else
    let place := 10 ^ (Nat.log2 n / 7 + 1)
    digitSum (n / place) + digitSum (n % place)

def main (args : List String) : IO Unit := do
  let n := match args with
    | [text] => text.toNat!
    | _ => 400000
  IO.println s!"{digitSum (product 1 n)}"
