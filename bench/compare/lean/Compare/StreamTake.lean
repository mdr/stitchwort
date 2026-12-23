import Std.Data.Iterators

-- The first N values of a Park-Miller generator (seed 42), each squared modulo
-- 1000003; those divisible by 3 are summed, without holding the values. The
-- argument is N (default 50000000).
--
-- Idioms: `Std.Iter.repeat`, then the `take`, `map`, `filter` and `fold` of
-- `Std`'s iterators (the module documentation of `Std.Data.Iterators`, and
-- lean-lang.org/doc/reference/latest/, "Iterators").

def nextDraw (seed : Nat) : Nat := seed * 48271 % 2147483647

def main (args : List String) : IO Unit := do
  let count := match args with
    | [text] => text.toNat!
    | _ => 50000000
  let total := (Std.Iter.repeat nextDraw 42).take count
    |>.map (fun draw => draw * draw % 1000003)
    |>.filter (fun value => value % 3 == 0)
    |>.fold (init := 0) (· + ·)
  IO.println s!"{total}"
