-- N! (default 400000) by a product tree, so that the large multiplications are
-- between numbers of like size, then the sum of its decimal digits, taken by
-- splitting the number at powers of ten until the parts are small enough to
-- print. The argument is N.
--
-- Idioms: structural splitting with `termination_by`, recursion by pattern
-- (lean-lang.org/doc/reference/latest/, "Recursive Definitions"), `Nat` as the
-- arbitrary-precision number ("Natural Numbers"), and `partial def` ("Partial
-- and Unsafe Definitions"). `toString n` on a `Nat` over 64 bits divides by ten
-- once per digit (`Nat.toDigits` in `Init/Data/Repr.lean`), so the number is
-- split first, on both sides, and only the small parts are printed.

/-- The product of the `count` numbers from `low`. -/
def product (low count : Nat) : Nat :=
  if _h0 : count = 0 then 1
  else if _h1 : count = 1 then low
  else
    let half := count / 2
    product low half * product (low + half) (count - half)
termination_by count

/-- `place` and its repeated squares up to `n`, largest first, put in front of
`found`. -/
partial def splitPoints (n place : Nat) (found : List Nat) : List Nat :=
  if n < place then found else splitPoints n (place * place) (place :: found)

/-- The sum of the decimal digits of `n`, which is below the square of the first
split point, or has at most 18 digits when there are none left. -/
def digitSum : List Nat → Nat → Nat
  | [], n => (toString n).foldl (fun sum digit => sum + (digit.toNat - '0'.toNat)) 0
  | place :: smaller, n => digitSum smaller (n / place) + digitSum smaller (n % place)

def main (args : List String) : IO Unit := do
  let n := match args with
    | [text] => text.toNat!
    | _ => 400000
  let factorial := product 1 n
  IO.println s!"{digitSum (splitPoints factorial 1000000000000000000 []) factorial}"
