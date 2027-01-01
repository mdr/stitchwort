-- One scrutinee may be another, or part of another, where neither the goal nor
-- a hypothesis mentions them: each is then a value the arms take apart, as a
-- helper's arguments would be. It comes about when an outer `match` has worked
-- out what the variables are: in `spare`'s second arm, checked once for each
-- way the first can fail, `ys` may be `[0, ..rest]` and `n` be `0`.
--
--   $ stitchwort run examples/accept/match-overlapping.sw
--   spare: [7, 4, 1, 9]
--   both: [6, 0]
--   renamed: [6, 0]
--   steps: [12, 1]
--   known: 5
import Std (Bool, IO, List, Nat, Option)

def spare (xs: List Nat) (o: Option Nat): Nat := match xs, o with
  | [0, _, .._], Some 2 => 7
  | ys, Some n =>
    match ys, n with
      | [a], b => a + b
      | _, 5 => 1
      | _, c => c
  | _, None => 9

-- One variable twice, and by two names.
def both (o: Option Nat): Nat := match o, o with
  | Some a, Some b => a + b
  | _, _ => 0

def renamed (o: Option Nat): Nat := match o with
  | p =>
    match o, p with
      | Some a, Some b => a + b
      | _, _ => 0

def steps (f: Nat → Nat) (n: Nat): Nat := match f n, f (f n) with
  | 0, 0 => 1
  | a, Succ b => a + b
  | Succ a, 0 => a

def known (n: Nat): Nat := match n, 0, [0, n] with
  | a, b, [c, d] => a + b + c + d
  | _, _, _ => 0

def main(): {IO} () :=
  IO.print "spare: ${[spare [0, 1] (Some 2), spare [0] (Some 4), spare [0, 3] (Some 5), spare [] None]}"
  IO.print "both: ${[both (Some 3), both None]}"
  IO.print "renamed: ${[renamed (Some 3), renamed None]}"
  IO.print "steps: ${[steps (k => 2 * k) 2 + 1, steps (k => k) 0]}"
  IO.print "known: ${known 2 + 1}"
