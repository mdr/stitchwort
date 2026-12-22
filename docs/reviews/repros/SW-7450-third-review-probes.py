"""Writes the third review's own probes for SW-7450 into a folder, beside
those of SW-7450-probes.py:

    python3 docs/reviews/repros/SW-7450-third-review-probes.py DIR

- r3-*: a type costly to write (2.6 M steps) with a huge number in it, under
  a binder so that it is read back whole.
- r3-fun-lam30-tower6: the same with 2^30 steps to write. Computed, it takes
  seconds; written out within the operation's own limits it would take the
  operation's steps, with none left to compute it after. r3-arms30-*: the
  same with 30 arms, some 60 read-backs that are costly both ways.
- r4-*: 30 arms; one hypothesis fails its attempt in every arm, another is
  cheap as written (2,600 or 41,000 steps) and holds a huge number.
- r5-*: 30 arms and three hypotheses whose attempts fail on big-number work.
"""

import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
folder = sys.argv[1]
names = {}
exec(open(os.path.join(HERE, "SW-7450-probes.py"), encoding="utf-8").read(), names)
costly, FAMILY = names["costly"], names["FAMILY"]


def write(name, source):
    with open(os.path.join(folder, name + ".sw"), "w", encoding="utf-8") as out:
        out.write("namespace Probe\n" + FAMILY + source)


two = "  | True => 0\n  | False => 1\n"
enum = "type E = " + " ".join(f"| E{i}" for i in range(30)) + "\n"
arms = "".join(f"  | E{i} => {i}\n" for i in range(30))
lam18 = costly(18, "x", "0")
for tower in (6, 7):
    write(
        f"r3-fun-lam18-tower{tower}",
        f"def pick (h: Nat -> Big2 {lam18} (tower {tower} 3 % 7)) (v: Bool): Nat := match v with\n" + two,
    )
lam30 = costly(30, "x", "0")
write(
    "r3-fun-lam30-tower6",
    f"def pick (h: Nat -> Big2 {lam30} (tower 6 3 % 7)) (v: Bool): Nat := match v with\n" + two,
)
write(
    "r3-arms30-fun-lam30-tower6",
    enum + f"def pick (h: Nat -> Big2 {lam30} (tower 6 3 % 7)) (e: E): Nat := match e with\n" + arms,
)
for n in (8, 12):
    write(
        f"r4-arms30-fun-lam18-then-fun-lam{n}-tower6",
        enum
        + f"def pick (h: Nat -> Big {lam18}) (k: Nat -> Big2 {costly(n, 'x', '0')} (tower 6 3 % 7)) (e: E): Nat := match e with\n"
        + arms,
    )
digits = costly(30, "x * x", "3")
write(
    "r5-arms30-digits30-3hyps",
    enum + f"def pick (h1: Big {digits}) (h2: Big {digits}) (h3: Big {digits}) (e: E): Nat := match e with\n" + arms,
)
