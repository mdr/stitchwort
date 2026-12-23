# chain.py STEPS DEPTH > file: the Option chain of crates/cli/tests/running/optimize.rs in a loop, then recursion DEPTH deep
import sys
steps, depth = map(int, sys.argv[1:3])
chain = "Some 3"
for i in range(steps):
    chain = f"andThen (pick (j % {i + 2} != n + {i}) (j + {i})) (x{i} => {chain})"
print(f'''import Std (IO, Nat, Option)

def pick (b: Bool) (x: Nat): Option Nat := if b then Some x else None

def andThen (o: Option Nat) (f: Nat → Option Nat): Option Nat := match o with
  | Some x => f x
  | None => None

def get (o: Option Nat): Nat := match o with
  | Some x => x * 3 + 1
  | None => 7

def deep (n: Nat): Nat := match n with
  | 0 => 0
  | Succ m =>
    let r := deep m
    if r % 3 == 0 then r + 2 else r + 1

def loop (i n acc: Nat): Nat := match i with
  | 0 => acc
  | Succ j => loop j n (acc + get ({chain}))

def main(): {{IO}} () :=
  let z := IO.readAll().length
  IO.print "${{loop 100000 z 0}} ${{deep (z + {depth})}}"''')
