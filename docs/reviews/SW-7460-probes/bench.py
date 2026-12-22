#!/usr/bin/env python3
"""bench.py build|run [--runs N] [--only a,b] [--variants x,y] (SW-7460)

Builds the comparison programs with Cranelift and through clang from the same
IR, checks each prints its expected.txt, and times them in alternating order
under /usr/bin/time -l (macOS). The variant `sp` is Cranelift's code with
one_sp_update.py's prologues. The least cycles of N runs is kept, with that run's
instructions and user time, and the load. Lean's executables (`lake build` in
bench/compare/lean) are timed too.

SW     the stitchwort to build with (its runtime library beside it)
CLANG  the clang to use
OUT    where the executables, inputs and results go
"""
import json, os, re, subprocess, sys, time, tomllib
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
SW, CLANG, OUT = os.environ["SW"], os.environ["CLANG"], Path(os.environ["OUT"])
sys.path.insert(0, str(ROOT / "bench/compare"))
CORE = "pidigits binary-trees memory-game dijkstra octopus disk expressions scan matcher bridge".split()
WIDE = "spectral-norm const-fold rbmap rbmap-ck mapops".split()
TWINS = "expressions-plain scan-plain dijkstra-plain".split()
VARIANTS = {"cl": "", "O1": f"{CLANG} -O1", "O2": f"{CLANG} -O2"}
VARIANTS |= {"sp": "", "O1mem": f"{CLANG} -O1 -DSW_PINNED_IN_MEMORY"}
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
            env = dict(os.environ, STITCHWORT_NATIVE_C=VARIANTS[v])
            if v == "sp":  # Cranelift's code, its prologues rewritten.
                env["CC"] = str(ROOT / "docs/reviews/SW-7460-probes/one-sp-cc.sh")
            cmd = [SW, "build", "--native", "--timings", "--verbose", target, *where, "-o", str(exe)]
            p = subprocess.run(cmd, cwd=ROOT, env=env, capture_output=True, text=True)
            if p.returncode:
                sys.exit(f"{name} {v}: {p.stderr}")
            out = run([exe, *args], source)[0]
            phases = "; ".join(l.strip() for l in p.stderr.splitlines() if "native" in l or "link" in l)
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


def main():
    names = option("--only", ",".join(CORE + WIDE + TWINS)).split(",")
    variants = option("--variants", "cl,sp,O1,O2").split(",")
    if sys.argv[1] == "build":
        return build(names, variants)
    runs, results = int(option("--runs", "5")), {}
    for name in names:
        e, source, args, expected = spec(name)
        cmds = {v: [OUT / f"{name}.{v}", *args] for v in variants}
        lean = ROOT / "bench/compare/lean/.lake/build/bin" / original(name).replace("-", "_")
        cmds["lean"] = [lean, *args]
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
