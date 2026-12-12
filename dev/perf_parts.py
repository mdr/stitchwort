#!/usr/bin/env python3
"""perf (user space) version of profile-native --by-instruction, and sw_global's share (SW-6723).

    nix develop .#compare -c python3 -I dev/perf_parts.py NAME... [--symbols sw_global,...]

For each program: builds the native executable with --pc-map, samples it with
`perf record -e cpu-clock:u -F 1999`, then (1) prints the share of each given
runtime symbol, and (2) for the samples in compiled bodies, folds the offset
within the body into parts with dev/profile_top.py's `fold` and prints each
part's share of ALL samples and of the compiled bodies' samples.
"""
import argparse, subprocess, sys, tomllib, re
from collections import Counter, defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "bench" / "compare")); sys.path.insert(0, str(ROOT / "dev"))
import compare, profile_top  # noqa: E402

SW = ROOT / "target/bench/x86_64-unknown-linux-musl/release/stitchwort"
ap = argparse.ArgumentParser()
ap.add_argument("names", nargs="+"); ap.add_argument("--freq", type=int, default=1999)
ap.add_argument("--symbols", default="sw_global")
ap.add_argument("--out", type=Path, default=ROOT / "target" / "perf-parts")
o = ap.parse_args(); o.out.mkdir(parents=True, exist_ok=True)
config = tomllib.loads((ROOT / "bench/compare/programs.toml").read_text())
for name in o.names:
    p = compare.Program(name, config[name])
    exe = o.out / name
    target = str(ROOT / p.target) if p.is_file else p.target
    cwd = ROOT if p.is_file else ROOT / "aoc"
    subprocess.run([str(SW), "build", "--native", "--pc-map", target, "-o", str(exe)], cwd=cwd, check=True)
    bodies = profile_top.load_pc_map(str(exe) + ".pcmap.json")
    data = o.out / f"{name}.data"
    stdin = open(p.input, "rb") if p.input else subprocess.DEVNULL
    subprocess.run(["perf", "record", "-q", "-F", str(o.freq), "-e", "cpu-clock:u", "-o", str(data), "--", str(exe), *p.args],
                   stdin=stdin, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, check=True)
    out = subprocess.run(["perf", "script", "-i", str(data), "-F", "ip,sym,symoff"], capture_output=True, text=True, check=True).stdout
    total = 0; syms = Counter(); offs = defaultdict(list)
    for line in out.splitlines():
        parts = line.strip().split(None, 1)
        if len(parts) < 2: continue
        total += 1
        m = re.match(r"(.*)\+0x([0-9a-f]+)$", parts[1])
        sym, off = (m.group(1), int(m.group(2), 16)) if m else (parts[1], 0)
        syms[sym] += 1
        if sym in bodies: offs[sym].append((off, 1))
    print(f"\n== {name}: {total} samples (~{total / o.freq:.1f} s)")
    for s in o.symbols.split(","):
        print(f"  {s}: {100 * syms[s] / total:.1f}%")
    agg = Counter(); body_total = 0
    for sym, lst in offs.items():
        parts_c, _, _, _ = profile_top.fold(lst, bodies[sym]); agg.update(parts_c); body_total += len(lst)
    print(f"  compiled bodies: {100 * body_total / total:.1f}% of samples; by part (share of all samples / of bodies):")
    for part, c in agg.most_common():
        print(f"    {100 * c / total:5.1f}% / {100 * c / body_total:5.1f}%  {part}")
