-- The effect-handlers benchmark suite's countdown
-- (github.com/effect-handlers/effect-handlers-bench), written for `StateM`: read
-- the number, put back one less, until it is zero. Prints the final state and
-- the number of steps. The argument is the starting number.
--
-- Idioms: `StateM` with `get` and `set` in a `do` block, and recursion on a
-- `Nat` by pattern (lean-lang.org/doc/reference/latest/, "Functors, Monads and
-- do-Notation" and "Recursive Definitions"). The state decides when the loop
-- stops, so it also counts down `fuel`, enough to reach the zero, as the
-- Stitchwort program does; that keeps the function total on both sides.

def countdown (steps : Nat) : Nat → StateM Nat Nat
  | 0 => return steps
  | fuel + 1 => do
    let remaining ← get
    if remaining == 0 then
      return steps
    else
      set (remaining - 1)
      countdown (steps + 1) fuel

def main (args : List String) : IO Unit := do
  let start := match args with
    | [text] => text.toNat!
    | _ => 300000000
  let (steps, final) := (countdown 0 (start + 1)).run start
  IO.println s!"{final} {steps}"
