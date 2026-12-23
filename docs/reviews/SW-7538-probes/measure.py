"""Cycles and instructions of each mode, least of RUNS, the tiny run taken off."""
import re, subprocess, sys
import os; os.chdir(os.path.dirname(os.path.abspath(__file__)))
runs, n = int(sys.argv[1]), sys.argv[2]
progs = {"sw": ("./loop-sw", ["plain", "state", "checked"]), "lean": ("lean/.lake/build/bin/loop", ["plain", "state", "checked", "mut"])}
def one(exe, mode, n):
    r = subprocess.run(["/usr/bin/time", "-l", exe, mode, n], capture_output=True, text=True)
    g = lambda k: int(re.search(r"(\d+)\s+" + k, r.stderr).group(1))
    return g("cycles elapsed"), g("instructions retired"), g("maximum resident set size"), r.stdout.strip()
rows = {}
for _ in range(runs):
    for lang, (exe, modes) in progs.items():
        for m in modes:
            base = one(exe, m, "1"); full = one(exe, m, n)
            rows.setdefault((lang, m), []).append((full[0] - base[0], full[1] - base[1], full[2], full[3]))
for (lang, m), v in rows.items():
    print(lang, m, "cycles %.3f G" % (min(x[0] for x in v) / 1e9), "instr %.3f G" % (min(x[1] for x in v) / 1e9), "rss %.0f MB" % (max(x[2] for x in v) / 1e6), "answer", {x[3] for x in v})
