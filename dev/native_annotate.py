#!/usr/bin/env python3
"""Annotate a macOS `sample` report of native code with bodies and bytecode (SW-7276).

    python3 -I dev/native_annotate.py REPORT PCMAP [--top N]

REPORT is what `sample PID SECONDS -file REPORT` wrote while PID ran
`stitchwort run --native` with `STITCHWORT_NATIVE_PC_MAP=PCMAP` set (the
file is written as the code loads, and holds each body's address in that
process; the format is in crates/native/src/pc_map_file.rs). Addresses are
only meaningful for the one run that wrote the map.

Prints, from the call graph's frames whose address is in a body's code,
self samples (a frame's count less its children's) by body, and by
instruction and part within the top bodies. Frames outside the bodies
(the runtime, `sw_prim`, drops) are summed by function name.
"""
import argparse
import re
import sys
from bisect import bisect_right
from collections import Counter

FRAME = re.compile(r"^(?P<lead>[ +!:|]*?)(?P<count>\d+)\s+(?P<name>.*?)\s+\[0x(?P<addr>[0-9a-fA-F]+)\]\s*$")


# Frames of threads that are blocked, not running: left out of the shares.
WAITING = ("__ulock_wait", "__sigwait", "__psynch", "__semwait", "mach_msg", "_pthread_cond_wait", "kevent", "__select")


def read_map(path):
    """Bodies as (start, size, symbol, instrs, stretches), sorted by start."""
    bodies = []
    for line in open(path):
        line = line.rstrip("\n")
        kind, _, rest = line.partition(" ")
        if kind == "B":
            start, size, symbol = rest.split(" ", 2)
            bodies.append((int(start, 16), int(size), symbol, {}, []))
        elif kind == "I":
            pc, _, text = rest.partition(" ")
            bodies[-1][3][int(pc)] = text
        elif kind == "S":
            lo, hi, pc, part = rest.split(" ")
            bodies[-1][4].append((int(lo), int(hi), None if pc == "-" else int(pc), part))
    bodies.sort(key=lambda b: b[0])
    return bodies


def self_samples(path):
    """(address, name, self samples) of each frame of the call graph that has an address."""
    frames = []  # (column, count, name, addr, children's total)
    out = []
    in_graph = False

    def close(depth):
        while len(frames) > depth:
            col, count, name, addr, kids = frames.pop()
            out.append((addr, name, count - kids))

    for line in open(path, errors="replace"):
        if line.startswith("Call graph:"):
            in_graph = True
            continue
        if in_graph and line.startswith(("Total number in stack", "Sort by top of stack")):
            break
        if not in_graph:
            continue
        m = FRAME.match(line)
        if not m:
            continue
        col = m.start("count")
        count = int(m.group("count"))
        while frames and frames[-1][0] >= col:
            close(len(frames) - 1)
        if frames:
            f = frames[-1]
            frames[-1] = (f[0], f[1], f[2], f[3], f[4] + count)
        frames.append((col, count, m.group("name"), int(m.group("addr"), 16), 0))
    close(0)
    return out


def find(bodies, starts, addr):
    i = bisect_right(starts, addr) - 1
    if i >= 0:
        start, size, symbol, instrs, stretches = bodies[i]
        if addr < start + size:
            return bodies[i]
    return None


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("report")
    ap.add_argument("pcmap")
    ap.add_argument("--top", type=int, default=5, help="bodies to break down (default 5)")
    o = ap.parse_args()
    bodies = read_map(o.pcmap)
    starts = [b[0] for b in bodies]
    per_body = Counter()
    per_instr = {}
    outside = Counter()
    total = waiting = 0
    for addr, name, n in self_samples(o.report):
        if n <= 0:
            continue
        if name.startswith(WAITING):
            waiting += n
            continue
        total += n
        body = find(bodies, starts, addr)
        if body is None:
            outside[re.sub(r"\s+\(in .*", "", name)] += n
            continue
        start, size, symbol, instrs, stretches = body
        per_body[symbol] += n
        offset = addr - start
        pc, part = None, "?"
        for lo, hi, p, pt in stretches:
            if lo <= offset < hi:
                pc, part = p, pt
                break
        per_instr.setdefault(symbol, Counter())[(pc, part)] += n
    if total == 0:
        sys.exit("no frames with addresses in the call graph")
    in_code = sum(per_body.values())
    print(
        f"{total} self samples (not counting {waiting} of threads blocked or waiting); "
        f"{in_code} ({100 * in_code / total:.1f}%) in compiled bodies"
    )
    print("\nBodies:")
    for symbol, n in per_body.most_common(20):
        print(f"  {n:7d} {100 * n / total:5.1f}%  {symbol}")
    for symbol, _ in per_body.most_common(o.top):
        instrs = next(b[3] for b in bodies if b[2] == symbol)
        print(f"\n{symbol}:")
        for (pc, part), n in per_instr[symbol].most_common(12):
            text = "(prologue/untagged)" if pc is None else f"pc {pc}: {instrs.get(pc, '?')}"
            print(f"  {n:7d} {100 * n / total:5.1f}%  {part:9s} {text}")
    print("\nOutside the bodies:")
    for name, n in outside.most_common(10):
        print(f"  {n:7d} {100 * n / total:5.1f}%  {name}")


if __name__ == "__main__":
    main()
