-- The starting number below N with the longest Collatz chain, and the chain's
-- length (Project Euler 14; at N = 1000000 it is 837799, of length 525).
-- Every start is followed to 1, with no memoising. The argument is N (default
-- 3000000; `-- 1000000` for Euler's size).
--
-- That every chain reaches 1 is the Collatz conjecture, so `chainLength` is
-- `Partial`, as the Lean program's is `partial def`.
import Std (Fail, IO, List, Nat)

def chainLength (n length: Nat): {Partial} Nat :=
  if n == 1 then length
  else if n % 2 == 0 then chainLength (n / 2) (length + 1)
  else chainLength (3 * n + 1) (length + 1)

--| A starting number and the length of its chain.
type Chain = { start: Nat, length: Nat }

--| The longer of `best` and `start`'s chain; on a tie, `best`.
def Chain.consider (best: Chain) (start: Nat): {Partial} Chain :=
  let length := chainLength start 1
  if length > best.length then { start, length } else best

def longest (start: Nat) (best: Chain): Nat → {Partial} Chain
  | Zero => best
  | Succ rest => longest (start + 1) (best.consider start) rest

def main(): {IO, Fail, Partial} () :=
  let limit := match IO.args() with
    | [] => 3000000
    | [text] => Fail.need text.toNat "expected no arguments, or a limit"
    | _ => Fail.fail "expected no arguments, or a limit"
  let best := longest 2 { start = 1, length = 1 } (limit - 2)
  IO.print "${best.start} ${best.length}"
