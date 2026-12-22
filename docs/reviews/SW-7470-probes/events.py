#!/usr/bin/env python3
"""events.py EXE TRACE: per bytecode instruction kind and part, how often it ran
in the traced windows, its machine instructions each time, and, for a count
taken or given up, how often it touched a count at all ("live")."""
import sys, runpy, re, io, contextlib
from collections import defaultdict
argv = sys.argv; sys.argv = [argv[0], argv[1], argv[2], "1"]
with contextlib.redirect_stdout(io.StringIO()):
    g = runpy.run_path(__file__.replace("events.py", "split.py"))
ev = defaultdict(lambda: [0, 0, 0, 0]); d, slide, cache, bodies, dis = (g[k] for k in ("d", "slide", "cache", "bodies", "dis"))
total = 0
for w in d["windows"]:
    last = None
    for raw in w:
        s, off, t, k = cache[raw - slide]; total += 1
        if not t or t[0] is None: continue
        ins = bodies[s]["instrs"][t[0]]
        key = (re.match(r"\w+", ins)[0] + (" " + re.search(r"op: ([\w()]+)", ins)[1] if "op:" in ins else ""), t[1])
        me = (s, t[0], t[1]); e = ev[key]
        if me != last: e[0] += 1; live = False
        last = me; e[1] += 1
        if k in ("load stack", "store stack"): e[3] += 1
        if t[1] in ("inc", "dec") and k == "store heap" and not live: live = True; e[2] += 1
print(f"{'instruction':28} {'part':9} {'share':>6} {'times':>7} {'each':>6} {'stack':>6} {'live':>5}")
for (i, p), (n, c, l, st) in sorted(ev.items(), key=lambda x: -x[1][1])[:32]:
    print(f"{i:28} {p:9} {100*c/total:5.1f}% {n:7} {c/n:6.1f} {st/n:6.1f} {100*l/n if p in ('inc','dec') else float('nan'):4.0f}%")
