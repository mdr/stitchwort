"""gen2check.py NEW BASE FROM TO: each program on NEW run, --machine, native, native --optimize,
against BASE with handler removal off (BASE itself may crash)."""
import subprocess, sys, os
from concurrent.futures import ThreadPoolExecutor
new, base, a, b = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4])
def go(cmd, env=None):
    p = subprocess.run(cmd, stdin=subprocess.DEVNULL, capture_output=True, text=True, timeout=90, env={**os.environ, **(env or {})})
    return p.returncode, p.stdout, p.stderr
def one(i):
    f = f"h/g{i:04}.sw"
    want = go([base, "run", f], {"STITCHWORT_DIRECT_HANDLERS": "0"})
    if want[0]: return i, "invalid: " + want[2][:200], 0
    crash = "panicked" in go([sys.argv[5], "run", f])[2]
    got = [go([new, "run", f])[:2], go([new, "run", "--machine", f])[:2]]
    for k, o in enumerate(([], ["--optimize"])):
        x = f"h/x{i}_{k}"; go([new, "build", "--native", *o, f, "-o", x]); got.append(go([x])[:2] if os.path.exists(x) else (99, "no build"))
        if os.path.exists(x): os.remove(x)
    return i, "same" if all(g == want[:2] for g in got) else f"DIFF {want[:2]} {got}", crash
with ThreadPoolExecutor(1) as ex: rs = list(ex.map(one, range(a, b)))
for i, r, c in rs:
    if r != "same": print(i, r)
print("same", sum(r == "same" for _, r, _ in rs), "of", len(rs), "; unfixed panics on", sum(c for _, _, c in rs))
