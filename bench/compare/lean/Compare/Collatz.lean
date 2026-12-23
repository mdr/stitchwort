-- The starting number below N with the longest Collatz chain, and the chain's
-- length (Project Euler 14). Every start is followed to 1, with no memoising.
-- The argument is N.
--
-- Idioms: `partial def` for a loop with no known termination (reference,
-- "Partial Functions",
-- lean-lang.org/doc/reference/latest/Definitions/Recursive-Definitions/);
-- `Id.run do` with `let mut` and `for` over a range (reference, "Functors,
-- Monads and do-Notation").

partial def chainLength (n length : Nat) : Nat :=
  if n == 1 then length
  else if n % 2 == 0 then chainLength (n / 2) (length + 1)
  else chainLength (3 * n + 1) (length + 1)

structure Chain where
  start : Nat
  length : Nat

def longest (limit : Nat) : Chain := Id.run do
  let mut best : Chain := { start := 1, length := 1 }
  for start in [2:limit] do
    let length := chainLength start 1
    if length > best.length then
      best := { start, length }
  return best

def main (args : List String) : IO Unit := do
  let limit := match args with
    | [text] => text.toNat!
    | _ => 3000000
  let best := longest limit
  IO.println s!"{best.start} {best.length}"
