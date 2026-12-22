#!/usr/bin/env python3
"""variants.py SW PROGRAM,... LETTERS,... [PROGRAM=FILE.sw ...]

Builds each program with the SW-7470 template edits LETTERS name (kinds.rs in
kinds.patch; "-" for none), checks it prints expected.txt and prints its least
instructions and cycles of RUNS (2) runs (/usr/bin/time -l), in thousands of
millions, and its peak memory."""
import os, re, subprocess, sys, tomllib
from pathlib import Path
ROOT = Path("/Users/agent/repos/mdr/stitchwort/.claude/worktrees/SW-7470"); OUT = Path(os.environ.get("OUT", ".")).resolve()
sw, names, sets = sys.argv[1], sys.argv[2].split(","), sys.argv[3].split(",")
extra = dict(a.split("=") for a in sys.argv[4:])
table = tomllib.loads((ROOT / "bench/compare/programs.toml").read_text())
for name in names:
    base = max((k for k in table if name.startswith(k) and (k != name or name not in extra)), key=len)
    e = table[name if name in table else base]; target = extra.get(name, e["stitchwort"])
    if target.endswith(".sw"): target = str(ROOT / target)
    source = OUT / f"{base}.in" if "source" in e else ROOT / e["input"] if "input" in e else "/dev/null"
    want = (ROOT / "bench/compare" / base / "expected.txt").read_bytes(); row = []
    for letters in sets:
        exe = OUT / f"v-{name}-{letters}"
        env = dict(os.environ, STITCHWORT_KINDS=letters.strip("-"), STITCHWORT_JOBS="2")
        where = ["--project", str(ROOT / "aoc")] if target.startswith("Aoc.") else []
        p = subprocess.run(["nice", "-n", "19", sw, "build", "--native", target, *where, "-o", str(exe)], env=env, capture_output=True, text=True, cwd=ROOT)
        if p.returncode: row.append("BUILD " + p.stderr[-300:]); continue
        least = None
        for _ in range(int(os.environ.get('RUNS', 2))):
            r = subprocess.run(["nice", "-n", "19", "/usr/bin/time", "-l", exe, *e.get("args", [])], stdin=open(source, "rb"), capture_output=True)
            if r.stdout != want: least = "WRONG"; print(r.stdout[:200], r.stderr[:300]); break
            n = float(re.search(rb"(\d+)\s+instructions retired", r.stderr)[1]) / 1e9
            c = float(re.search(rb"(\d+)\s+cycles elapsed", r.stderr)[1]) / 1e9
            m = int(re.search(rb"(\d+)\s+maximum resident", r.stderr)[1]) >> 20
            least = tuple(map(min, least, (n, c, m))) if least else (n, c, m)
        row.append(least if isinstance(least, str) else f"{least[0]:.2f}/{least[1]:.2f}/{least[2]}M"); exe.unlink()
    print(f"{name:14}", *[f"{s}:{v}" for s, v in zip(sets, row)], flush=True)
