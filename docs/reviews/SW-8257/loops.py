#!/usr/bin/env python3
"""loops.py SHAPE K: a loop under K handlers, to standard output (SW-8257).

The program takes the number of rounds as its argument. SHAPE:

  stops-in    K-1 abilities that only stop, and `State Nat`, whose handler is the innermost
  stops-out   the same, the state's handler the outermost, the K-1 catches inside it
  resumes-in  K abilities that resume (counters); each round performs the innermost's
  resumes-out the same, each round performing the outermost's

Each round of the first two performs two `State` operations and tests for each stop, which
never happens; each round of the others performs one operation.
"""
import sys

READ = ["def main(): {IO} () :=", "  let rounds := (IO.args ()).head.flatMap .toNat |> .getOr 3"]


def stops(k, inside):
    out = ["namespace Probe", "", "import Std (Empty, IO, List, Nat, Option, State, Text)", ""]
    for i in range(k - 1):
        out += [f"ability E{i} where", f"  stop{i}: Nat → {{E{i}}} Empty", "",
                f"def caught{i} (prog: () → {{E{i} | e}} Nat): {{e}} Nat :=",
                "  handle prog() with",
                "    | return x => x",
                f"    | E{i}.stop{i} n, _ => {i + 1}000 + n", ""]
    row = ", ".join([f"E{i}" for i in range(k - 1)] + ["State Nat"])
    out += [f"def loop: Nat → Nat → {{{row}}} Nat",
            "  | 0, acc => acc",
            "  | Succ n, acc =>",
            "    State.modify (s => s + 1)",
            "    let s := State.get ()"]
    out += [f"    let _ := if s == {10**9 + i} then Empty.absurd (E{i}.stop{i} s) else 0" for i in range(k - 1)]
    out += ["    loop n ((acc + s) % 1000007)", ""] + READ
    body = "loop rounds 0"
    if inside:
        body = f"State.eval 0 (() => {body})"
    for i in range(k - 1):
        body = f"caught{i} (() => {body})"
    if not inside:
        body = f"State.eval 0 (() => {body})"
    return out + [f'  IO.print "${{{body}}}"']


def resumes(k, inside):
    out = ["namespace Probe", "", "import Std (IO, List, Nat, Option, Text)", ""]
    for i in range(k):
        out += [f"ability C{i} where", f"  next{i}: () → {{C{i}}} Nat", "",
                f"def count{i} (prog: () → {{C{i} | e}} Nat): {{e}} Nat :=",
                "  let go: Nat → {e} Nat :=",
                "    handle prog() with",
                "      | return x => s => x + s",
                f"      | C{i}.next{i} _, k => s => k s (s + 1)",
                "  go 0", ""]
    at = 0 if inside else k - 1
    out += [f"def loop: Nat → Nat → {{{', '.join(f'C{i}' for i in range(k))}}} Nat",
            "  | 0, acc => acc",
            f"  | Succ n, acc => loop n ((acc + C{at}.next{at}()) % 1000007)", ""] + READ
    body = "loop rounds 0"
    for i in range(k):
        body = f"count{i} (() => {body})"
    return out + [f'  IO.print "${{{body}}}"']


if __name__ == "__main__":
    shape, k = sys.argv[1], int(sys.argv[2])
    make = stops if shape.startswith("stops") else resumes
    print("\n".join(make(k, shape.endswith("-in"))))
