#!/usr/bin/env python3
"""grow.py K F [SEED [RUNS]]: a program with K failing abilities and F functions, to standard output.

A reconstruction (SW-7623) from the description of `g1`-`g3` in ../SW-7580-review.md; the
script the review ran was scratch and is lost, so its programs are like these, not the same.

Each function runs over a shuffled subset (at least half) of the K abilities, with `State Nat`
at a random place in it, and calls itself and up to two earlier functions whose abilities are
among its own. `main` runs the last RUNS functions (every one, if not given), each under the
handlers of its own abilities in a random order with the state's at a random depth, and prints
the answer, which says which handler caught and with what. The same arguments give the same
program.
"""
import random
import sys


def program(k, f, seed, runs):
    r = random.Random(seed)
    out = ["namespace Probe", "", "import Std (Empty, IO, Nat, Pair, State, Text)", ""]
    for i in range(k):
        out += [f"ability E{i} where", f"  stop{i}: Nat → {{E{i}}} Empty", ""]
        out += [f"def caught{i} (prog: () → {{E{i} | e}} Nat): {{e}} Nat :=",
                "  handle prog() with",
                "    | return x => x",
                f"    | E{i}.stop{i} n, _ => {i + 1}000 + n", ""]
    rows = []
    for i in range(f):
        fails = r.sample(range(k), r.randrange((k + 1) // 2, k + 1))
        row = [f"E{a}" for a in fails]
        row.insert(r.randrange(len(row) + 1), "State Nat")
        callees = [j for j in range(i) if set(rows[j]) <= set(fails)]
        calls = r.sample(callees, min(2, len(callees)))
        rows.append(fails)
        out += [f"def f{i}: Nat → {{{', '.join(row)}}} Nat",
                "  | Zero => State.get ()",
                "  | Succ n =>",
                f"    State.modify (s => s + {r.randrange(1, 9)})",
                "    let s := State.get ()"]
        for a in r.sample(fails, min(2, len(fails))):
            m = r.choice([17, 23, 31, 41])
            out.append(f"    let _ := if s % {m} == {r.randrange(m)} then Empty.absurd (E{a}.stop{a} s) else 0")
        for c, j in enumerate(calls):
            out.append(f"    let x{c} := f{j} n")
        parts = [f"x{c}" for c in range(len(calls))]
        out += [f"    let y := f{i} n", f"    ({' + '.join(parts + ['y', 's'])}) % 1000", ""]
    out += ["def main(): {IO} () :="]
    for i in range(f - min(runs, f), f):
        order = r.sample(rows[i], len(rows[i]))
        depth = r.randrange(len(order) + 1)
        start = r.randrange(9)
        body = f"f{i} 4"
        for d, a in enumerate(order):
            if d == depth:
                body = f"State.eval {start} (() => {body})"
            body = f"caught{a} (() => {body})"
        if depth == len(order):
            body = f"State.eval {start} (() => {body})"
        out.append(f'  IO.print "f{i}: ${{{body}}}"')
    return "\n".join(out) + "\n"


if __name__ == "__main__":
    args = [int(a) for a in sys.argv[1:]]
    k, f, seed, runs = args + [1, args[1]][len(args) - 2:] if len(args) < 4 else args
    sys.stdout.write(program(k, f, seed, runs))
