#!/usr/bin/env python3
"""check_sp.py BEFORE.O AFTER.O (llvm-objdump on the PATH): checks what
one_sp_update.py did, from the disassembly of both. Every stretch of
instructions that differs is run on a symbolic machine, before and after, and
must leave the same stack pointer, x29, registers and memory, storing and
loading only at or above the stack pointer of the moment (so that a signal
can't overwrite a saved register)."""
import re, subprocess, sys


def code(path):
    said = subprocess.run(["llvm-objdump", "-d", "--no-show-raw-insn", "--no-leading-addr", path],
                          capture_output=True, text=True, check=True).stdout
    return [l.split(";")[0].strip() for l in said.splitlines() if l.startswith((" ", "\t"))]


def run(stretch):
    regs, memory, seen = {"sp": ("sp", 0)}, {}, []
    value = lambda r: regs.get(r, (r, 0))
    def access(sp):
        assert sp >= regs["sp"][1], (stretch, "below the stack pointer")
    for line in stretch:
        op, rest = line.split(None, 1)
        args = [a.strip() for a in re.sub(r"[\[\]]", "", rest).split(",")]
        number = lambda t: int(t.lstrip("#").rstrip("!"), 0)
        if op in ("stp", "str", "ldp", "ldr"):
            n = 2 if op.endswith("p") else 1
            names, after = args[:n], [number(a) for a in args[n + 1:]]
            assert args[n] == "sp", line
            sp = regs["sp"][1]
            post, pre = "], #" in rest, rest.endswith("!")
            at = sp + (after[0] if after and not post else 0)
            if pre:
                regs["sp"] = ("sp", at)
            access(at)
            for i, r in enumerate(names):
                if op[0] == "s":
                    memory[at + 8 * i] = value(r)
                else:
                    regs[r] = memory.get(at + 8 * i, ("mem", at + 8 * i))
            if post:
                regs["sp"] = ("sp", sp + after[0])
        elif op in ("add", "sub") and args[1] == "sp":
            base = value("sp")[1]
            regs[args[0]] = ("sp", base + (number(args[2]) if op == "add" else -number(args[2])))
        elif op == "mov" and args[1] == "sp":
            regs[args[0]] = value("sp")
        else:
            sys.exit(f"not expected in a changed stretch: {line}")
    return regs, memory


before, after = code(sys.argv[1]), code(sys.argv[2])
assert len(before) == len(after)
i = stretches = 0
while i < len(before):
    if before[i] == after[i]:
        i += 1
        continue
    j = i
    while j < len(before) and (before[j] != after[j] or (j + 1 < len(before) and before[j + 1] != after[j + 1])):
        j += 1
    a, b = run(before[i:j]), run(after[i:j])
    assert a == b, (before[i:j], after[i:j], a, b)
    stretches += 1
    i = j
print(f"{stretches} changed stretches, each the same before and after")
