#!/usr/bin/env python3
"""bench.py build|run|table [--runs N] [--only a,b] [--variants x,y] (SW-7469)

Builds the comparison programs with `build --native` (cl) and `build
--optimize` (opt), checks each prints its expected.txt, and times them in
alternating order under /usr/bin/time -l (macOS). The least cycles of N runs is
kept, with that run's instructions and user time, and the load.

SW   the stitchwort to build with (its runtime library beside it): `task
     build:base`'s
OUT  where the executables, inputs, caches and results go
"""
import json, math, os, re, subprocess, sys, tomllib
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
SW, OUT = os.environ["SW"], Path(os.environ["OUT"])
sys.path.insert(0, str(ROOT / "bench/compare"))
CORE = "pidigits binary-trees memory-game dijkstra octopus disk expressions scan matcher bridge".split()
WIDE = "spectral-norm const-fold rbmap rbmap-ck mapops".split()
TWINS = "expressions-plain scan-plain dijkstra-plain".split()
VARIANTS = {"cl": ["--native"], "opt": ["--optimize"]}
PLAIN = "binary-trees rbmap const-fold expressions-plain scan-plain dijkstra-plain".split()
table = tomllib.loads((ROOT / "bench/compare/programs.toml").read_text())
table["dijkstra-plain"] = dict(
    table["dijkstra"], stitchwort="docs/reviews/SW-7456-probes/dijkstra-plain.sw"
)


def option(name, default):
    return sys.argv[sys.argv.index(name) + 1] if name in sys.argv else default


def scaled(name, e):
    text = (ROOT / e["source"]).read_text().strip("\n")
    n, how = e["repeat"], e["scale"]
    if how == "lines":
        out = "\n".join([text] * n)
    elif how == "messages":
        rules, messages = text.split("\n\n")
        out = rules + "\n\n" + "\n".join([messages] * n)
    elif how == "join0":
        out = "0".join([text] * n)
    else:
        rows = [line * n for line in text.split("\n")]
        out = "\n".join(rows * n)
    path = OUT / f"{name}.in"
    path.write_text(out + "\n")
    return path


def original(name):
    return name.removesuffix("-plain")


def spec(name):
    e = table[name]
    source = scaled(name, e) if "source" in e else ROOT / e["input"] if "input" in e else None
    expected = (ROOT / "bench/compare" / original(name) / "expected.txt").read_bytes()
    return e, source, e.get("args", []), expected


def build(names, variants):
    done = {}
    for name in names:
        e, source, args, expected = spec(name)
        target = e["stitchwort"]
        where = ["--project", "aoc"] if target.startswith("Aoc.") else []
        for v in variants:
            exe = OUT / f"{name}.{v}"
            cmd = [SW, "build", *VARIANTS[v], "--timings", "--verbose", target, *where, "-o", str(exe)]
            cmd += ["--cache-dir", str(OUT / f"cache-{v}")]
            p = subprocess.run(cmd, cwd=ROOT, capture_output=True, text=True)
            if p.returncode:
                sys.exit(f"{name} {v}: {p.stderr}")
            out = run([exe, *args], source)[0]
            phases = "; ".join(l.strip() for l in p.stderr.splitlines() if re.search("native|clang: comp|link", l))
            ok = "ok" if out == expected else "WRONG"
            done[f"{name}.{v}"] = {"size": exe.stat().st_size, "phases": phases, "ok": ok}
            print(name, v, ok, exe.stat().st_size, phases, flush=True)
    (OUT / "built.json").write_text(json.dumps(done, indent=1))


def run(cmd, source):
    with open(source or "/dev/null", "rb") as stdin:
        p = subprocess.run(["/usr/bin/time", "-l", *map(str, cmd)], stdin=stdin, capture_output=True)
    if p.returncode:
        sys.exit(f"{cmd}: {p.stderr.decode()}")
    said = p.stderr.decode()
    pick = lambda pattern: float(re.search(r"([\d.]+)\s+" + pattern, said).group(1))
    return p.stdout, pick("cycles elapsed"), pick("instructions retired"), pick("user")


def ratios():
    results = json.loads((OUT / option("--save", "results.json")).read_text())
    for group in [CORE, WIDE, PLAIN, CORE + WIDE + TWINS]:
        rows = [results[n] for n in group if n in results]
        mean = lambda i: math.prod(r["cl"][i] / r["opt"][i] for r in rows) ** (1 / max(len(rows), 1))
        print(f"{len(rows)} programs: {mean(0):.3f} times in cycles, {mean(1):.3f} in instructions")
    for n, r in results.items():
        print(f"| {n} | {r['cl'][0]/1e9:.2f} | {r['opt'][0]/1e9:.2f} | {r['cl'][0]/r['opt'][0]:.2f} | {r['cl'][1]/1e9:.2f} | {r['opt'][1]/1e9:.2f} |")


def main():
    names = option("--only", ",".join(CORE + WIDE + TWINS)).split(",")
    variants = option("--variants", "cl,opt").split(",")
    if sys.argv[1] == "build":
        return build(names, variants)
    if sys.argv[1] == "table":
        return ratios()
    runs, results = int(option("--runs", "5")), {}
    for name in names:
        e, source, args, expected = spec(name)
        cmds = {v: [OUT / f"{name}.{v}", *args] for v in variants}
        best, load = {}, os.getloadavg()[0]
        for r in range(runs):
            order = list(cmds) if r % 2 == 0 else list(cmds)[::-1]
            for v in order:
                out, *numbers = run(cmds[v], source)
                assert out == expected, (name, v)
                best[v] = min(best.get(v, numbers), numbers)
        results[name] = {"load": load, **best}
        line = " ".join(f"{v} {b[0]/1e9:.3f}G/{b[1]/1e9:.2f}G/{b[2]:.2f}s" for v, b in best.items())
        print(f"{name:18} load {load:.1f} {line}", flush=True)
    (OUT / option("--save", "results.json")).write_text(json.dumps(results, indent=1))


if __name__ == "__main__":
    main()
