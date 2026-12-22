#!/usr/bin/env python3
"""clif2c.py DUMP NAME... > out.c

Translates the Cranelift IR of the named bodies in a STITCHWORT_NATIVE_DUMP
listing into C, one C function per body, instruction for instruction: the
same loads, stores, tests, calls and exits, in the same blocks. Compiling the
result with clang shows what an optimising compiler makes of exactly the code
Stitchwort's native compiler hands Cranelift (SW-7456,
docs/proposals/native-gap.md). It reads only the handful of instructions
binary-trees' hot bodies use and stops on any other.

A body is `R3 f_<N>(...)` in clang's `swiftcall` convention (three result
words in registers, as Cranelift's `tail` convention returns them); a runtime
helper is `ext_<N>`, to be defined by the driver (bt_clif_driver.c); the
pinned register (the steps left) is the global `pinned`.
"""
import re
import sys

MASK = {"i8": "0xffull", "i16": "0xffffull", "i32": "0xffffffffull", "i64": None}
CC = {"eq": "==", "ne": "!=", "ult": "<", "ule": "<=", "ugt": ">", "uge": ">="}


def bodies(dump, names):
    """The IR text of each named body: from its `function` line to `}`."""
    lines = open(dump).read().split("\n")
    out = {}
    for i, line in enumerate(lines):
        m = re.match(r"==== (\S+) \(body(\d+)\)", line)
        if m and m.group(1) in names:
            j = i + 1
            end = lines.index("}", j)
            out[m.group(1)] = lines[j : end + 1]
    return out


def number(text):
    return int(text.replace("_", ""), 0)


def translate(lines):
    head = re.match(r"function u0:(\d+)\((.*)\) -> i64, i64, i64 tail \{", lines[0])
    assert head, lines[0]
    me = head.group(1)
    slots, sigs, fns, alias, types = {}, {}, {}, {}, {}
    body, values, externs = [], set(), {}

    def val(v):
        v = v.strip()
        while v in alias:
            v = alias[v]
        values.add(v)
        return v

    def addr(text):
        m = re.match(r"(v\d+)(?:\+(\d+))?$", text.strip())
        assert m, text
        return f"({val(m.group(1))} + {m.group(2) or 0})"

    def edge(text):
        m = re.match(r"(block\d+)(?:\((.*)\))?$", text.strip())
        assert m, text
        args = [val(a) for a in m.group(2).split(",")] if m.group(2) else []
        return m.group(1), args

    def goto(text):
        block, args = edge(text)
        if not args:
            return f"goto {block};"
        temps = " ".join(f"uint64_t t{i} = {a};" for i, a in enumerate(args))
        sets = " ".join(f"PARAM_{block}_{i} = t{i};" for i in range(len(args)))
        return f"{{ {temps} {sets} goto {block}; }}"

    def call(fn, args):
        target, sig = fns[fn]
        args = ", ".join(val(a) for a in args.split(",")) if args.strip() else ""
        if sigs[sig][1] == "tail":
            return f"f_{target}({args})"
        externs[target] = sigs[sig]
        return f"ext_{target}({args})"

    params = {}
    for line in lines[1:]:
        line = line.split(";")[0].rstrip()
        s = line.strip()
        if not s or s == "}":
            continue
        if m := re.match(r"(ss\d+) = explicit_slot (\d+)", s):
            slots[m.group(1)] = int(m.group(2))
        elif m := re.match(r"(sig\d+) = \((.*?)\)(?: -> (.*?))? (\w+)$", s):
            count = len(m.group(2).split(",")) if m.group(2) else 0
            results = len(m.group(3).split(",")) if m.group(3) else 0
            sigs[m.group(1)] = (count, m.group(4), results)
        elif m := re.match(r"(fn\d+) = (?:colocated )?u0:(\d+) (sig\d+)", s):
            fns[m.group(1)] = (m.group(2), m.group(3))
        elif m := re.match(r"(block\d+)(?:\((.*?)\))?(?: cold)?:$", s):
            names = [p.split(":")[0].strip() for p in m.group(2).split(",")] if m.group(2) else []
            params[m.group(1)] = names
            for n in names:
                values.add(n)
            body.append(f"{m.group(1)}:;")
            for i, n in enumerate(names):
                body.append(f"  {n} = PARAM_{m.group(1)}_{i};")
        elif m := re.match(r"(v\d+) -> (v\d+)$", s):
            alias[m.group(1)] = m.group(2)
        elif m := re.match(r"(v\d+), (v\d+), (v\d+) = call (fn\d+)\((.*)\)$", s):
            a, b, c = (val(m.group(i)) for i in (1, 2, 3))
            body.append(f"  {{ R3 r = {call(m.group(4), m.group(5))}; {a} = r.a; {b} = r.b; {c} = r.c; }}")
        elif m := re.match(r"(v\d+), (v\d+) = u(add|mul)_overflow\.i64 (v\d+), (v\d+)$", s):
            a, b = val(m.group(1)), val(m.group(2))
            body.append(f"  {{ uint64_t sum; {b} = __builtin_{m.group(3)}_overflow({val(m.group(4))}, {val(m.group(5))}, &sum); {a} = sum; }}")
            types[b] = "i8"
        elif m := re.match(r"(v\d+) = (\w+)(?:\.(\w+))? ?(.*)$", s):
            v, op, ty, rest = val(m.group(1)), m.group(2), m.group(3), m.group(4)
            ops = [x.strip() for x in rest.split(",")] if rest else []
            if op == "iconst":
                types[v] = ty
                n = number(ops[0])
                if MASK[ty]:
                    n &= int(MASK[ty][:-3], 16)
                body.append(f"  {v} = {n & 0xFFFFFFFFFFFFFFFF}ull;")
            elif op in ("band", "bor", "bxor", "iadd", "isub", "imul", "ushr", "ishl"):
                a, b = val(ops[0]), val(ops[1])
                ty = ty or types.get(a, "i64")
                types[v] = ty
                sign = {"band": "&", "bor": "|", "bxor": "^", "iadd": "+", "isub": "-", "imul": "*", "ushr": ">>", "ishl": "<<"}[op]
                expr = f"{a} {sign} {b}"
                body.append(f"  {v} = ({expr}){' & ' + MASK[ty] if MASK[ty] else ''};")
            elif op == "select":
                types[v] = ty or types.get(val(ops[1]), "i64")
                body.append(f"  {v} = {val(ops[0])} ? {val(ops[1])} : {val(ops[2])};")
            elif op in ("udiv", "urem"):
                types[v] = ty or "i64"
                body.append(f"  {v} = {val(ops[0])} {'/' if op == 'udiv' else '%'} {val(ops[1])};")
            elif op == "umin":
                types[v] = ty or "i64"
                body.append(f"  {v} = {val(ops[0])} < {val(ops[1])} ? {val(ops[0])} : {val(ops[1])};")
            elif op == "icmp":
                cc, a = ops[0].split()
                types[v] = "i8"
                body.append(f"  {v} = {val(a)} {CC[cc]} {val(ops[1])};")
            elif op == "load":
                types[v] = ty
                c_type = {"i64": "uint64_t", "i8": "uint8_t", "i32": "uint32_t"}[ty]
                body.append(f"  {v} = *({c_type} *){addr(rest.split()[-1])};")
            elif op == "stack_addr":
                m2 = re.match(r"(ss\d+)(?:\+(\d+))?$", ops[0])
                types[v] = "i64"
                body.append(f"  {v} = (uint64_t)({m2.group(1)} + {m2.group(2) or 0});")
            elif op == "get_pinned_reg":
                body.append(f"  {v} = pinned;")
            elif op == "get_stack_pointer":
                body.append(f"  {v} = (uint64_t)__builtin_frame_address(0);")
            elif op in ("ireduce", "uextend"):
                types[v] = ty
                body.append(f"  {v} = {val(ops[0])}{' & ' + MASK[ty] if MASK[ty] else ''};")
            elif op == "call":
                m2 = re.match(r"(fn\d+)\((.*)\)$", rest)
                body.append(f"  {v} = {call(m2.group(1), m2.group(2))};")
            else:
                sys.exit(f"unknown instruction: {s}")
        elif m := re.match(r"store(?:\.(\w+))?(?: notrap| aligned)* (v\d+), (.*)$", s):
            v = val(m.group(2))
            ty = m.group(1) or types.get(v, "i64")
            c_type = {"i64": "uint64_t", "i8": "uint8_t", "i32": "uint32_t"}[ty]
            body.append(f"  *({c_type} *){addr(m.group(3))} = {v};")
        elif m := re.match(r"jump (.*)$", s):
            body.append("  " + goto(m.group(1)))
        elif m := re.match(r"brif (v\d+), (block\d+(?:\(.*?\))?), (block\d+(?:\(.*?\))?)$", s):
            body.append(f"  if ({val(m.group(1))}) {goto(m.group(2))} else {goto(m.group(3))}")
        elif m := re.match(r"br_table (v\d+), (block\d+), \[(.*)\]$", s):
            cases = " ".join(f"case {i}: goto {b.strip()};" for i, b in enumerate(m.group(3).split(",")))
            body.append(f"  switch ({val(m.group(1))}) {{ {cases} default: goto {m.group(2)}; }}")
        elif m := re.match(r"return_call (fn\d+)\((.*)\)$", s):
            body.append(f"  return {call(m.group(1), m.group(2))};")
        elif m := re.match(r"return (v\d+), (v\d+), (v\d+)$", s):
            body.append(f"  return (R3){{{val(m.group(1))}, {val(m.group(2))}, {val(m.group(3))}}};")
        elif m := re.match(r"call (fn\d+)\((.*)\)$", s):
            body.append(f"  {call(m.group(1), m.group(2))};")
        elif m := re.match(r"set_pinned_reg (v\d+)$", s):
            body.append(f"  pinned = {val(m.group(1))};")
        elif s.startswith("trap"):
            body.append("  __builtin_trap();")
        else:
            sys.exit(f"unknown line: {s}")

    count = len(head.group(2).split(","))
    first = next(b for b in params if len(params[b]) == count and body[0].startswith(b))
    out = [f"SW R3 f_{me}({', '.join(f'uint64_t a{i}' for i in range(count))}) {{"]
    out += [f"  char {s}[{n}] __attribute__((aligned(8)));" for s, n in slots.items()]
    locals_ = sorted(values, key=lambda v: int(v[1:]))
    out.append("  uint64_t " + ", ".join(locals_) + ";")
    for block, names in params.items():
        if names:
            out.append("  uint64_t " + ", ".join(f"PARAM_{block}_{i}" for i in range(len(names))) + ";")
    out += [f"  PARAM_{first}_{i} = a{i};" for i in range(count)]
    out += body + ["}"]
    proto = f"SW R3 f_{me}({', '.join(['uint64_t'] * count)});"
    return proto, out, externs


def main():
    dump, names = sys.argv[1], sys.argv[2:]
    found = bodies(dump, names)
    missing = [n for n in names if n not in found]
    if missing:
        sys.exit(f"not in the dump: {missing}")
    protos, code, externs = [], [], {}
    for name in names:
        proto, out, ext = translate(found[name])
        protos.append(proto + f"  // {name}")
        code += [""] + out
        externs.update(ext)
    print("#include <stdint.h>")
    print("typedef struct { uint64_t a, b, c; } R3;")
    print("#define SW __attribute__((swiftcall, noinline))")
    print("extern uint64_t pinned;")
    for target, (count, _, results) in sorted(externs.items()):
        print(f"{'uint64_t' if results else 'void'} ext_{target}({', '.join(['uint64_t'] * count)});")
    print("\n".join(protos))
    print("\n".join(code))


main()
