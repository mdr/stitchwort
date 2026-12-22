#!/usr/bin/env python3
"""split.py EXE TRACE TOTAL_G [--bodies N] [--walk SYMBOL N]

Where a traced run's instructions go (trace.py's output): by symbol, by the
pc map's part, by bytecode instruction, and by kind of machine instruction.
TOTAL_G is the whole run's instructions (/usr/bin/time -l), to scale shares.
--walk prints N traced instructions from the first entry to SYMBOL."""
import bisect, json, re, subprocess, sys
from collections import Counter, defaultdict
exe, trace, total = sys.argv[1], sys.argv[2], float(sys.argv[3])
opt = lambda n, d: sys.argv[sys.argv.index(n) + 1] if n in sys.argv else d
syms = []
for l in subprocess.run(["nm", "-n", exe], capture_output=True, text=True).stdout.splitlines():
    p = l.split(" ", 2)
    if len(p) == 3 and p[0] and p[1] in "tT": syms.append((int(p[0], 16), p[2].removeprefix("_")))
starts = [s[0] for s in syms]
try: bodies = {b["symbol"]: b for b in json.load(open(exe + ".pcmap.json"))["bodies"]}
except FileNotFoundError: bodies = {}
dis = {}
for l in subprocess.run(["/usr/bin/objdump", "-d", "--no-show-raw-insn", exe], capture_output=True, text=True).stdout.splitlines():
    m = re.match(r"\s*([0-9a-f]+):\s+(\S+)\s*(.*)", l)
    if m: dis[int(m[1], 16)] = (m[2], m[3])
def short(n):
    n = re.sub(r"^__ZN|17h[0-9a-f]{16}E.*$", "", n)
    return n[:70]
def where(pc):
    i = bisect.bisect_right(starts, pc) - 1
    if i < 0 or pc - starts[i] > 200000 or pc >= 0x110000000: return None, 0
    return syms[i][1], pc - starts[i]
def tag(sym, off):
    b = bodies.get(sym)
    if not b: return None
    s = b["stretches"]; i = bisect.bisect_right([x[0] for x in s], off) - 1
    if i < 0 or off >= s[i][1]: return None
    return s[i][2], s[i][3]
def kind(pc):
    op, a = dis.get(pc, ("?", ""))
    st = "[sp" in a or "[x29" in a or "[fp" in a
    if op.startswith(("ld",)): return "load stack" if st else "load heap"
    if op.startswith("st"): return "store stack" if st else "store heap"
    if op in ("bl", "blr", "ret", "retab", "b", "br", "braa", "blraa") : return "jump/call/ret"
    if op.startswith(("b.", "cb", "tb")): return "cond branch"
    if op.startswith(("cmp", "ccmp", "tst", "cset", "csel", "cinc", "ccmn", "cmn", "fcmp")): return "compare/select"
    if op.startswith(("mov",)): return "move/const"
    return "arith/addr"
d = json.load(open(trace)); slide = d["slide"]
bysym, bypart, byop, bykind, rtk, byinstr = Counter(), Counter(), Counter(), Counter(), Counter(), defaultdict(Counter)
n = 0; cache = {}; unk = Counter(); callers = Counter()
for w in d["windows"]:
    last = "(before the window)"
    for raw in w:
        pc = raw - slide; n += 1
        if pc not in cache:
            s, off = where(pc); cache[pc] = (s, off, tag(s, off) if s else None, kind(pc))
        s, off, t, k = cache[pc]
        bysym[short(s) if s else "system library"] += 1
        native = s in bodies
        if native: last = f"{s} {t[0]} {bodies[s]['instrs'][t[0]]}" if t and t[0] is not None else s
        else: callers[last] += 1
        (bykind if native else rtk)[k] += 1
        if t:
            i, part = t; ins = bodies[s]["instrs"][i] if i is not None else "-"
            bypart[part] += 1; byop[(re.match(r"\w+|-", ins)[0] + (" " + re.search(r"op: ([\w()]+)", ins)[1] if "op:" in ins else ""), part)] += 1
            byinstr[s][(i, ins, part)] += 1
        elif native: bypart["?"] += 1
g = lambda c: f"{100*c/n:5.1f}%  {total*c/n:6.2f} G"
if "--walk" in sys.argv:
    want, count = opt("--walk", ""), int(sys.argv[sys.argv.index("--walk") + 2]); last = None
    for w in d["windows"]:
        for j, raw in enumerate(w):
            if j + count < len(w) and cache[raw - slide][0] == want and cache[raw - slide][1] == 0:
                for r in w[j:j + count]:
                    s, off, t, k = cache[r - slide]
                    head = (s, t)
                    if head != last: print(f"--- {short(s or 'system')} {bodies[s]['instrs'][t[0]] if t and t[0] is not None else ''} [{t[1] if t else ''}]"); last = head
                    print("   ", hex(r - slide)[-5:], *dis.get(r - slide, ("?",)))
                sys.exit()
print(f"{exe}: {n} traced instructions stand for {total} G")
print("\nby symbol"); [print(" ", g(c), s) for s, c in bysym.most_common(int(opt("--top", 22)))]
nat = sum(bypart.values()); print(f"\ncompiled bodies {g(nat)}; the runtime and system {g(n-nat)}")
print("\nthe runtime, by the compiled code that called it"); [print(" ", g(c), s) for s, c in callers.most_common(int(opt("--callers", 12)))]
print("\ncompiled code by part"); [print(" ", g(c), s) for s, c in bypart.most_common()]
print("\ncompiled code by bytecode instruction"); [print(" ", g(c), *s) for s, c in byop.most_common(int(opt("--ops", 24)))]
print("\ncompiled code by machine instruction"); [print(" ", g(c), s) for s, c in bykind.most_common()]
print("\nruntime by machine instruction"); [print(" ", g(c), s) for s, c in rtk.most_common()]
for s, c in sorted(((s, sum(v.values())) for s, v in byinstr.items()), key=lambda x: -x[1])[:int(opt("--bodies", 0))]:
    print(f"\n{s} {g(c)}")
    for (i, ins, part), k in sorted(byinstr[s].items(), key=lambda x: (x[0][0] if x[0][0] is not None else -1)):
        if k * 1000 > n: print("   ", g(k), i, ins, part)
