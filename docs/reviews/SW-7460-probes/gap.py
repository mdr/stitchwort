"""Cycles of the comparison programs: Lean, and one or more stitchwort builds,
ordinary and --optimize.  build LABEL=SW ... | run N LABEL ...
Runs alternate within each round; the null program's cycles are taken off."""
import os, re, shlex, statistics, subprocess, sys, tomllib, json
from pathlib import Path
ROOT = Path("/Users/agent/repos/mdr/stitchwort"); S = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT / "bench/compare"))
import compare as C
entries = tomllib.loads((ROOT / "bench/compare/programs.toml").read_text())
progs = [C.Program(n, e) for n, e in entries.items()]
progs = [p for p in progs if (p.set == "core" and p.name != "null" and p.lean_file.exists()) or p.name in ("null", "const-fold", "rbmap", "spectral-norm")]
def exe(p, label): return S / "bin" / label / p.name
if sys.argv[1] == "build":
    (S / "bin").mkdir(exist_ok=True)
    print("lean", C.build_lean([p for p in progs if p.lean_file.exists()], {}), flush=True)
    for spec in sys.argv[2:]:
        label, sw = spec.split("=")
        for kind, flags in ((label, []), (label + "+opt", ["--optimize"])):
            (S / "bin" / kind).mkdir(exist_ok=True)
            for p in progs:
                t = str(ROOT / p.target) if p.is_file else p.target
                r = subprocess.run([sw, "build", "--native", *flags, "--cache-dir", str(S / ("cache-" + label)), t, "-o", str(exe(p, kind))], cwd=ROOT if p.is_file else ROOT / "aoc", capture_output=True, text=True)
                if r.returncode: print("FAIL", kind, p.name, (r.stderr or r.stdout)[-300:], flush=True)
                else:
                    out = C.run_once(p, shlex.join([str(exe(p, kind)), *p.args]))
                    if out[0] != p.expected: print("WRONG ANSWER", kind, p.name, out[2], flush=True)
        print("built", label, flush=True)
    for p in progs:
        if p.lean_file.exists() and C.run_once(p, p.command("lean", ""))[0] != p.expected: print("WRONG ANSWER lean", p.name)
else:
    n, labels = int(sys.argv[2]), sys.argv[3:]
    kinds = ["lean"] + [k for l in labels for k in (l, l + "+opt")]
    got = {}
    for p in progs:
        for i in range(n):
            for k in kinds:
                if k == "lean":
                    if not p.lean_file.exists(): continue
                    cmd = shlex.split(p.command("lean", ""))
                else: cmd = [str(exe(p, k)), *p.args]
                with open(p.input or os.devnull, "rb") as f:
                    r = subprocess.run(["/usr/bin/time", "-l", *cmd], stdin=f, capture_output=True, text=True, errors="replace")
                m = re.search(r"(\d+)\s+cycles elapsed", r.stderr)
                got.setdefault((p.name, k), []).append(int(m.group(1)))
    med = {key: statistics.median(v) for key, v in got.items()}
    json.dump({f"{a}|{b}": v for (a, b), v in got.items()}, open(S / "runs.json", "w"))
    print("| program | " + " | ".join(kinds) + " |"); print("|" + "---|" * (len(kinds) + 1))
    ratios = {}
    for p in progs:
        if p.name == "null": continue
        net = {k: med[p.name, k] - med.get(("null", k), 0) for k in kinds if (p.name, k) in med}
        cells = []
        for k in kinds:
            if k not in net: cells.append("-"); continue
            if k == "lean": cells.append(f"{net[k]/1e9:.3f} G"); continue
            x = net[k] / net["lean"]; cells.append(f"{net[k]/1e9:.3f} G ({x:.2f}x)")
            if p.set == "core": ratios.setdefault(k, []).append(x)
        spread = max((max(v) - min(v)) / statistics.median(v) for (a, _), v in got.items() if a == p.name)
        print(f"| {p.name} | " + " | ".join(cells) + f" | spread {spread:.0%}")
    for k, v in ratios.items(): print(f"core geometric mean {k}: {C.geomean(v):.3f}x Lean over {len(v)}")
