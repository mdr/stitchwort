#!/usr/bin/env python3
"""table.py OUT: the report's tables from bench.py's results.json and built.json."""
import json, re, sys
from math import prod
from pathlib import Path

out = Path(sys.argv[1])
r, b = json.loads((out / "results.json").read_text()), json.loads((out / "built.json").read_text())
CORE = "pidigits binary-trees memory-game dijkstra octopus disk expressions scan matcher bridge".split()
WIDE = "spectral-norm const-fold rbmap rbmap-ck mapops".split()
TWINS = "expressions-plain scan-plain dijkstra-plain".split()
PLAIN = ["binary-trees", "rbmap", "const-fold", *TWINS]
mean = lambda xs: prod(xs) ** (1 / len(xs))
cycles = lambda n, v: r[n][v][0]
PAIRS = [("cl", "sp"), ("cl", "O1"), ("cl", "O2"), ("sp", "O1"), ("cl", "lean"), ("sp", "lean"), ("O1", "lean"), ("O2", "lean")]
print("| Program | " + " | ".join(["cl G", "sp G", "O1 G", "O2 G", "Lean G"] + [f"{a}/{c}" for a, c in PAIRS]) + " |")
print("|---" + "|---:" * (5 + len(PAIRS)) + "|")
for n in CORE + WIDE + TWINS:
    cells = [f"{cycles(n, v)/1e9:.2f}" for v in ("cl", "sp", "O1", "O2", "lean")]
    print(f"| {n} | " + " | ".join(cells + [f"{cycles(n, a)/cycles(n, c):.2f}" for a, c in PAIRS]) + " |")
for name, group in [("core ten", CORE), ("wide five", WIDE), ("plain six", PLAIN), ("plain without binary-trees", PLAIN[1:]), ("three twins", TWINS), ("all 18", CORE + WIDE + TWINS)]:
    print(f"| {name} | | | | | | " + " | ".join(f"{mean([cycles(n, a)/cycles(n, c) for n in group]):.2f}" for a, c in PAIRS) + " |")
print("\ninstructions, G:")
for n in CORE + WIDE + TWINS:
    print(f"| {n} | " + " | ".join(f"{r[n][v][1]/1e9:.2f}" for v in ("cl", "sp", "O1", "O2", "lean")) + f" | {r[n]['load']:.1f} |")
print("\nbuild: bodies, ms native code cl O1 O2, size cl O1 O2, frame cl O1 O2")
for n in CORE + WIDE + TWINS:
    p = [b[f"{n}.{v}"] for v in ("cl", "O1", "O2")]
    find = lambda pattern: [re.search(pattern, x["phases"]).group(1) for x in p]
    ms, frame = find(r"in ([\d.]+) ms"), find(r"at most (\d+) bytes")
    cache = re.search(r"(\d+) functions compiled, (\d+)", p[0]["phases"])
    print(f"| {n} | {find('compiled ([0-9]+) of')[0]} | {ms[0]} ({cache.group(1)} compiled) | {ms[1]} | {ms[2]} | " + " | ".join(f"{x['size']/1e6:.2f}" for x in p) + " | " + " | ".join(frame) + " |")
