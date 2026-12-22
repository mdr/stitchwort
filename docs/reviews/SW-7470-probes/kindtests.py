#!/usr/bin/env python3
"""kindtests.py EXE TRACE: the share of traced instructions that ask what kind
a value is (is it a number, does it hold a reference), found by their shape in
the machine code: a tag byte taken out, compared, combined and branched on.
Approximate; on memory-game-plain a count by hand gave 39% where this gives 37."""
import bisect, json, re, subprocess, sys
exe, trace = sys.argv[1:3]
d = json.load(open(trace)); slide = d["slide"]
bodies = {b["symbol"] for b in json.load(open(exe + ".pcmap.json"))["bodies"]}
out = lambda *c: subprocess.run(c, capture_output=True, text=True).stdout.splitlines()
syms = [(int(p[0], 16), p[2].removeprefix("_")) for p in (l.split(" ", 2) for l in out("nm", "-n", exe)) if len(p) == 3 and p[0] and p[1] in "tT"]
starts = [s[0] for s in syms]
def name(pc):
    i = bisect.bisect_right(starts, pc) - 1
    return syms[i][1] if i >= 0 and pc < 0x110000000 else None
code = {int(m[1], 16): (m[2], m[3]) for l in out("/usr/bin/objdump", "-d", "--no-show-raw-insn", exe) if (m := re.match(r"\s*([0-9a-f]+):\s+(\S+)\s*(.*)", l))}
kind, tags, body = set(), set(), None
for pc, (op, a) in sorted(code.items()):
    if name(pc) != body: body = name(pc); tags = set()
    if body not in bodies: continue
    regs = [r[1:] for r in re.findall(r"\b[xw]\d+\b", a)]; dst = regs[0] if regs else None
    before = code.get(pc - 4, ("",))[0] if pc - 4 in kind else ""
    makes = op == "and" and a.endswith("#0xff") or op == "mov" and "#0xf34" in a or op == "cset" and before == "cmp" or op in ("and", "lsr", "orr") and set(regs[1:]) & tags
    asks = op in ("cmp", "tst", "tbz", "tbnz", "cbz", "cbnz") and dst in tags or op.startswith("b.") and before in ("tst", "cmp")
    if makes: tags.add(dst)
    elif dst and not op.startswith(("st", "b", "c", "tst")): tags.discard(dst)
    if makes or asks: kind.add(pc)
pcs = [r - slide for w in d["windows"] for r in w]
ours = [pc for pc in pcs if name(pc) in bodies]; k = sum(pc in kind for pc in ours)
print(f"{exe}: kind tests {100 * k / len(pcs):.1f}% of all instructions, {100 * k / len(ours):.1f}% of compiled code")
