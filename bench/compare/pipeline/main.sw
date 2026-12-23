-- Chains of library calls over N numbers: `map`, `filter`, `zip` and a fold;
-- a sort with a comparator closure; then a function composed from 50 closures,
-- mapped over an array and summed. The argument is N (default 2000000).
import Std (Array, Fail, IO, List, Nat)

def main(): {IO, Fail} () :=
  let count := match IO.args() with
    | [] => 2000000
    | [text] => Fail.need text.toNat "expected no arguments, or a count"
    | _ => Fail.fail "expected no arguments, or a count"
  -- The function adding 0, 1, ..., 49 in turn, as 50 closures each calling
  -- the one before it.
  let composed := (List.range 0 50).foldLeft ((x => x): Nat → Nat) (inner k => x => inner x + k)
  let numbers := List.range 0 count
  let kept := numbers.map (n => 3 * n + 1) |>.filter (n => n % 2 == 0)
  let dot := numbers.zip kept |>.foldLeft 0 (sum pair => sum + pair.fst * pair.snd)
  let descending := kept.map (n => n * 7919 % 1000003) |>.sortBy (x y => Ord.compare y x)
  let total := descending.toArray.map composed |>.foldLeft 0 (sum n => sum + n)
  IO.print "kept ${kept.length}"
  IO.print "dot ${dot}"
  IO.print "largest ${descending.take 3}"
  IO.print "total ${total}"
