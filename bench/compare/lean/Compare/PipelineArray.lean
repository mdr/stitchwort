-- `pipeline` (Pipeline.lean) on arrays throughout, what a Lean programmer would
-- likely hold two million numbers in. Stitchwort's side is the same program as
-- for the list pair: the two structures differ in kind.
--
-- Idioms: the `Array` functions, chained with dot notation, and `Array.qsort`
-- with a strict `Bool` order (lean-lang.org/doc/reference/latest/, "Arrays").
-- `Array.mergeSort`, the sort `Pipeline.lean` uses on lists, took about 20%
-- more cycles.

def main (args : List String) : IO Unit := do
  let count := match args with
    | [text] => text.toNat!
    | _ => 2000000
  -- 50 closures each calling the one before it, as in Pipeline.lean.
  let composed : Nat → Nat := (List.range 50).foldl (fun inner k => fun x => inner x + k) id
  let numbers := Array.range count
  let kept := numbers.map (fun n => 3 * n + 1) |>.filter (fun n => n % 2 == 0)
  let dot := numbers.zip kept |>.foldl (fun sum (a, b) => sum + a * b) 0
  let descending := kept.map (fun n => n * 7919 % 1000003) |>.qsort (fun x y => y < x)
  let total := descending.map composed |>.foldl (fun sum n => sum + n) 0
  IO.println s!"kept {kept.size}"
  IO.println s!"dot {dot}"
  IO.println s!"largest {(descending.take 3).toList}"
  IO.println s!"total {total}"
