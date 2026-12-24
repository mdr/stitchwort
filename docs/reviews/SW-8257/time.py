#!/usr/bin/env python3
"""time.py ROUNDS PROGRAM...: nanoseconds of processor time a round takes (SW-8257).

Each PROGRAM is an executable that takes the number of rounds as its argument. They are run
one at a time, the whole list three times over; the median of the three is printed with the
least and most, less the time of a run of no rounds, and the machine's load."""
import os
import statistics
import subprocess
import sys


def seconds(program, rounds):
    before = os.times()
    out = subprocess.run([program, str(rounds)], capture_output=True, text=True, timeout=110)
    after = os.times()
    if out.returncode != 0:
        sys.exit(f"{program}: {out.returncode} {out.stderr[:300]}")
    used = after.children_user + after.children_system - before.children_user - before.children_system
    return used, out.stdout.strip()


rounds, programs = int(sys.argv[1]), sys.argv[2:]
print(f"load {os.getloadavg()[0]:.1f}, {rounds} rounds")
runs = {p: [] for p in programs}
said = {}
for _ in range(3):
    for p in programs:
        idle, _ = seconds(p, 0)
        used, said[p] = seconds(p, rounds)
        runs[p].append((used - idle) / rounds * 1e9)
for p in programs:
    r = sorted(runs[p])
    print(f"{os.path.basename(p):18} {statistics.median(r):9.0f} ns/round  ({r[0]:.0f} to {r[-1]:.0f})  {said[p]}")
print(f"load {os.getloadavg()[0]:.1f}")
