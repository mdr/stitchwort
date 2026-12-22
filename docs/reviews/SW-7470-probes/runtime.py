#!/usr/bin/env python3
"""runtime.py EXE TRACE TOTAL_G: the runtime's instructions, split into making
cells, freeing them, and the rest (by the function they are in)."""
import bisect, json, re, subprocess, sys
from collections import Counter
exe, trace, total = sys.argv[1], sys.argv[2], float(sys.argv[3])
d = json.load(open(trace)); slide = d["slide"]
bodies = {b["symbol"] for b in json.load(open(exe + ".pcmap.json"))["bodies"]}
syms = []
for l in subprocess.run(["nm", "-n", exe], capture_output=True, text=True).stdout.splitlines():
    p = l.split(" ", 2)
    if len(p) == 3 and p[0] and p[1] in "tT": syms.append((int(p[0], 16), p[2].removeprefix("_")))
starts = [s[0] for s in syms]
def kind(s):
    if re.search(r"drop|Drop|XNtNtNtCsjIpoR|RcSNtNt.*5value|XNt|free|take_owned|take_from|7release|NtB5_6Fields|2rcINtB5_2Rc", s) and not re.search("page_free_list_extend|cell_new", s): return "freeing"
    if re.search(r"malloc|cell_new|alloc_small|page_free_list_extend|page_fresh|mi_heap|bitmap|arena|segment|10cell_cache", s): return "making"
    return "the rest"
c, rest = Counter(), Counter(); n = 0
for w in d["windows"]:
    for r in w:
        pc = r - slide; n += 1; i = bisect.bisect_right(starts, pc) - 1
        s = syms[i][1] if i >= 0 and pc < 0x110000000 else "system"
        if s in bodies: c["compiled"] += 1; continue
        k = kind(s); c[k] += 1
        if k == "the rest": rest[s[:90]] += 1
print(exe, *[f"{k} {100 * v / n:.1f}% {total * v / n:.2f} G;" for k, v in c.most_common()])
for s, v in rest.most_common(6): print(f"   {100 * v / n:.1f}%", s)
