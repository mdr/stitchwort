-- Chains of library calls over N numbers: `map`, `filter`, `zip` and a fold;
-- a sort with a comparator closure; then a function composed from 50 closures,
-- mapped over an array and summed. The argument is N (default 2000000).
--
-- Idioms: the `List` and `Array` functions, chained with dot notation
-- (lean-lang.org/doc/reference/latest/, "Linked Lists" and "Arrays");
-- `List.mergeSort` with a `Bool` order.

def main (args : List String) : IO Unit := do
  let count := match args with
    | [text] => text.toNat!
    | _ => 2000000
  -- The function adding 0, 1, ..., 49 in turn, as 50 closures each calling the
  -- one before it. Built here rather than in a definition of its own: Lean
  -- gives a definition of a function type that argument, and would build the
  -- closures again for every number.
  let composed : Nat → Nat := (List.range 50).foldl (fun inner k => fun x => inner x + k) id
  let numbers := List.range count
  let kept := numbers.map (fun n => 3 * n + 1) |>.filter (fun n => n % 2 == 0)
  let dot := numbers.zip kept |>.foldl (fun sum (a, b) => sum + a * b) 0
  let descending := kept.map (fun n => n * 7919 % 1000003) |>.mergeSort (fun x y => y ≤ x)
  let total := descending.toArray.map composed |>.foldl (fun sum n => sum + n) 0
  IO.println s!"kept {kept.length}"
  IO.println s!"dot {dot}"
  IO.println s!"largest {descending.take 3}"
  IO.println s!"total {total}"
