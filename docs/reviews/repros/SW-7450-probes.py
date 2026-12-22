"""Writes SW-7450's probes, one .sw file each, into a folder:

    python3 docs/reviews/repros/SW-7450-probes.py DIR

Run each with `stitchwort check --no-cache --timings=all FILE` (with
STITCHWORT_NO_EQUATIONS=1, so that only the definition's own time shows), and
compare the row of `pick`. All but the last should check.

- lam-*: a call that steps at once and drops a lambda whose body takes 2^N
  steps to evaluate, in a goal and in a hypothesis.
- digits-*: the same with a body that squares 3 2^N times.
- tree-*: a call that drops a tree of 2^40 nodes that shares its parts, in the
  goal and a hypothesis of a plain match and of one on an indexed family, in a
  hypothesis of a match on a number, and in one that the arms return: the six
  programs SW-7455 made check again.
- arms30-*: that tree in a hypothesis of a match with 30 arms (SW-7458), and
  beside `tower 6 3 % 7` in another.
- arms30-one-type: both in one hypothesis's type, with `tower 7 3`. This one
  computes the number (over 15 s, as before SW-7450): the type is too large as
  written and too costly computed, and it is read back whole one way or the other.
"""

import os
import sys

FAMILY = """type V (a: Type): Nat → Type = | N: V a 0 | C (x: a) (xs: V a n): V a (Succ n)
type T = | Leaf | Node (l: T) (r: T)
def ignoreFun: Bool -> (Nat -> Nat) -> Nat
  | True, t => 0
  | False, t => 1
def ignoreTree: Bool -> T -> Nat
  | True, t => 0
  | False, t => 1
def tower: Nat -> Nat -> Nat
  | 0, x => x
  | Succ k, x => tower k (x * x * x * x * x * x * x * x * x * x * x * x * x * x * x * x)
type Big (k: Nat) = | MkBig (n: Nat)
type Big2 (j: Nat) (k: Nat) = | MkBig2 (n: Nat)
"""


def costly(n, f0, arg):
    term = f"ignoreFun True ((u: Nat) => f{n} {arg})"
    for i in range(n, 0, -1):
        term = f"((f{i}: Nat -> Nat) => {term}) ((x: Nat) => f{i - 1} (f{i - 1} x))"
    return f"(((f0: Nat -> Nat) => {term}) ((x: Nat) => {f0}))"


def tree(n=40):
    term = f"ignoreTree True v{n}"
    for i in range(n - 1, 0, -1):
        term = f"(v{i + 1} => {term}) (Node v{i} v{i})"
    return f"((v1 => {term}) (Node Leaf Leaf))"


def matches(call):
    """A plain and a family match, with `call` in the goal and a hypothesis."""
    plain, family = "  | True => {}\n  | False => {}\n", "  | N => {}\n  | C x xs => {}\n"
    big, nat = ("MkBig 0", "MkBig 1"), ("0", "1")
    return {
        "goal": f"def pick (v: Bool): Big {call} := match v with\n" + plain.format(*big),
        "hyp": f"def pick (h: Big {call}) (v: Bool): Nat := match v with\n" + plain.format(*nat),
        "family-goal": f"def pick (m: Nat) (v: V Nat m): Big {call} := match v with\n"
        + family.format(*big),
        "family-hyp": f"def pick (m: Nat) (h: Big {call}) (v: V Nat m): Nat := match v with\n"
        + family.format(*nat),
    }


def main(folder):
    os.makedirs(folder, exist_ok=True)

    def write(name, source):
        with open(os.path.join(folder, name + ".sw"), "w", encoding="utf-8") as out:
            out.write("namespace Probe\n" + FAMILY + source)

    for kind, f0, arg in (("lam", "x", "0"), ("digits", "x * x", "3")):
        for n in (22, 30):
            for shape, source in matches(costly(n, f0, arg)).items():
                write(f"{kind}{n}-{shape}", source)
    for shape, source in matches(tree()).items():
        write(f"tree-{shape}", source)
    big = f"Big {tree()}"
    write("tree-nat", f"def pick (b: {big}) (n: Nat): Nat := match n with\n  | 0 => 0\n  | Succ k => k\n")
    write("tree-used", f"def pick (v: Bool) (b: {big}): Big 0 := match v with\n  | True => b\n  | False => b\n")
    enum = "type E = " + " ".join(f"| E{i}" for i in range(30)) + "\n"
    arms = "".join(f"  | E{i} => {i}\n" for i in range(30))
    for name, binders in {
        "plain": f"(h: Big {tree()})",
        "fun": f"(h: Nat -> Big {tree()})",
        "fun-and-tower": f"(h: Nat -> Big {tree()}) (k: Nat -> Big (tower 6 3 % 7))",
        "one-type": f"(h: Nat -> Big2 {tree()} (tower 7 3 % 7))",
    }.items():
        write(f"arms30-{name}", enum + f"def pick {binders} (e: E): Nat := match e with\n" + arms)


main(sys.argv[1])
