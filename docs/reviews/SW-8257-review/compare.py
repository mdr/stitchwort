"""compare.py BINARY STD CACHE [--wrong] PROGRAM...: every way of running each program, compared.

BINARY is built with switches.patch. Each program runs on the evaluator, then on the machine and
natively with handler removal off, on with the old reader, and on with the new; every mapping's
rules are compared as well, the old reader with 100 times the fuel where it ran out. `routed` is how
many operations went through the effect runtime (0 is also what a program without a twin prints).
`--wrong`: the new reader against one whose `force` gives another constant's value, once.
"""
import os, re, subprocess, sys, time
b, std, cache = sys.argv[1:4]
rest = sys.argv[4:]
wrong = rest[:1] == ["--wrong"]
if wrong: rest = rest[1:]
def run(path, *flags, **env):
    e = {**os.environ, "STITCHWORT_8257_COUNT": "1", **{k: "1" for k in env.pop("sw", [])}, **env}
    p = subprocess.run([b, "run", *flags, "--std-dir", std, "--cache-dir", cache, path],
                       capture_output=True, text=True, env=e, timeout=600)
    m = re.findall(r"8257 count folds=(\d+) twins=(\d+) residual=(\d+) refused=(\d+) hash=(\w+)", p.stderr)
    w = re.search(r"still on the effect runtime: ([\d,]+) operations routed", p.stderr)
    d = re.findall(r"8257 both .*", p.stderr)
    return (p.returncode, p.stdout), (m[-1] if m else None), (int(w[1].replace(",", "")) if w else 0), d, p.stderr
OFF = {"STITCHWORT_DIRECT_HANDLERS": "0"}
OLD = {"STITCHWORT_8257_EAGER": "1"}
tot = dict(programs=0, changed=0, fewer=0, bad=0, refused=0)
for path in rest:
    n = os.path.basename(path)[:-3]
    ref, _, _, _, err = run(path, "--reference")
    if ref[0] != 0:
        print(n, "NOT RUN", err[-300:].replace("\n", " | "), flush=True); tot["refused"] += 1; continue
    ways = [("off", OFF), ("old", OLD), ("new", {})]
    if wrong: ways = [("new", {}), ("wrong", {"STITCHWORT_8257_WRONG": "1"})]
    bad, info = [], {}
    for way, env in ways:
        for how in ("--machine", "--native"):
            out, m, _, _, err = run(path, how, **env)
            if out != ref: bad.append(f"{way}{how}"); open(f"bad-{n}-{way}{how}", "w").write(out[1] + "\n----\n" + err)
            if how == "--machine": info[way] = m
        _, _, routed, _, _ = run(path, "--machine", "--profile", **env)
        info[way] = (*info[way], routed)
    if wrong:
        print(n, "bad", bad, info, flush=True); tot["programs"] += 1; tot["bad"] += bool(bad); continue
    both = run(path, "--machine", STITCHWORT_8257_BOTH="1")[3]
    diff = sum("DIFFERENT" in x for x in both)
    kinds = {}
    for x in both:
        k = re.search(r"old=(\w+) new=(\w+)", x)
        if k: kinds[k[1] + ">" + k[2]] = kinds.get(k[1] + ">" + k[2], 0) + 1
    o, w = info["old"], info["new"]
    changed = o[4] != w[4]
    tot["programs"] += 1; tot["changed"] += changed; tot["fewer"] += w[5] < o[5]; tot["bad"] += bool(bad) or diff > 0
    print(f"{n}: {len(ref[1].splitlines())} lines, {len(set(l.split(': ')[-1] for l in ref[1].splitlines()))} distinct; bad {bad}; rules differ {diff}; {kinds}; folds/twins/residual/refused off {info['off'][:4]} old {o[:4]} new {w[:4]}; routed {info['off'][5]}/{o[5]}/{w[5]}; {'CHANGED' if changed else 'same code'}", flush=True)
print("TOTAL", tot, flush=True)
