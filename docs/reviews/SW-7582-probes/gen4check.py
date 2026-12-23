"""gen4check.py NEW BASE FROM TO DIR: each of DIR's programs on NEW (run, --machine, --js, native,
native --optimize) against BASE with handler removal off, one at a time. Also counts the programs
NEW gave a handler twin that ticks, so a run where nothing was rewritten shows."""
import subprocess, sys, os
new, base, a, b, d = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4]), sys.argv[5]
def go(cmd, env=None):
    p = subprocess.run(cmd, stdin=subprocess.DEVNULL, capture_output=True, text=True, timeout=90, env={**os.environ, **(env or {})})
    return p.returncode, p.stdout, p.stderr
same = invalid = twinned = 0
for i in range(a, b):
    f = f"{d}/g{i:04}.sw"
    want = go([base, "run", "--machine", f], {"STITCHWORT_DIRECT_HANDLERS": "0"})
    if want[0]:
        invalid += 1; print(i, "invalid:", want[2][:300]); continue
    sizes = go([new, "run", "--machine", f], {"STITCHWORT_DIRECT_SIZES": "1"})
    twinned += "[handled][direct]" in sizes[2]
    got = [sizes[:2], go([new, "run", f])[:2], go([new, "run", "--js", f])[:2]]
    for k, o in enumerate(([], ["--optimize"])):
        x = f"{d}/x{i}_{k}"; go([new, "build", "--native", *o, f, "-o", x]); got.append(go([x])[:2] if os.path.exists(x) else (99, "no build"))
        if os.path.exists(x): os.remove(x)
    if all(g == want[:2] for g in got): same += 1
    else: print(i, "DIFF", want[:2], got)
print("same", same, "of", b - a, "; invalid", invalid, "; with a ticking twin", twinned, flush=True)
