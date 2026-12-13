"""Self and inclusive time by source function, inlined frames resolved, from a
samply profile on macOS (SW-6766).

dev/prof-summary.py counts by symbol, so everything inlined into a big
function (the machine's `run`, most of the effect runtime) lands on it. This
one puts every frame address of the stitchwort binary through `atos -i`,
which needs line tables: build with `--profile trace` and keep the binary's
.dSYM beside it (copy `target/trace/deps/stitchwort-*.dSYM` along with the
binary). A frame in a file of SRC_DIR is labelled `file:fn`, after the `fn`
line that most closely precedes it (`file:(top)` before the first); inside
machine.rs's `run`, by the `Instr::` arm instead (`machine:run/Perform`).
Self time goes to the innermost labelled frame; allocator frames are
`alloc:SYMBOL`; samples outside the binary go to their library.

    nix shell nixpkgs#python3 -c python3 -I dev/samply_by_source.py \\
        crates/rt/src PROFILE.json.gz BINARY [--top N] [--focus LABEL] \\
        [--lines FN,...] [--union 'LABEL,LABEL;LABEL'] [--raw]

The profile is from `samply record --save-only --unstable-presymbolicate`.
--focus keeps only samples with LABEL on the stack; --lines labels the
named functions by line (`machine:perform:644`); --union prints, for each
`;`-separated group, the share of samples with any of its labels on the
stack. --raw labels inlined frames from files outside SRC_DIR (the Rust
standard library's Rc and drop glue, say) by their source file:line instead
of folding them into the enclosing function.
"""
import argparse, gzip, json, os, re, subprocess
from collections import Counter

ap = argparse.ArgumentParser()
ap.add_argument("src")
ap.add_argument("profile")
ap.add_argument("binary")
ap.add_argument("--top", type=int, default=40)
ap.add_argument("--focus")
ap.add_argument("--lines", default="")
ap.add_argument("--union")
ap.add_argument("--raw", action="store_true", help="label inlined frames outside src by file:line")
o = ap.parse_args()
by_line = set(o.lines.split(","))

marks = {}
for name in os.listdir(o.src):
    if not name.endswith(".rs"):
        continue
    found, in_run = [], False
    for i, line in enumerate(open(os.path.join(o.src, name)).read().splitlines(), 1):
        m = re.match(r"\s*(?:pub(?:\([a-z]+\))?\s+)?(?:unsafe\s+)?fn\s+([a-z_0-9]+)", line)
        if m:
            in_run = name == "machine.rs" and line.startswith("fn run(")
            found.append((i, m.group(1)))
        elif in_run and (m := re.match(r" {16}Instr::([A-Za-z]+)", line)):
            found.append((i, "run/" + m.group(1)))
    marks[name] = found


def label(file, line):
    best = "(top)"
    for i, n in marks[file]:
        if i > line:
            break
        best = n
    return f"{file[:-3]}:{best}" + (f":{line}" if best in by_line else "")


p = json.load(gzip.open(o.profile))
t = max(p["threads"], key=lambda t: t["samples"]["length"])
st, ft, fn, rt = t["stackTable"], t["frameTable"], t["funcTable"], t["resourceTable"]
libs = p["libs"]
own = next(i for i, lib in enumerate(libs) if lib["name"].startswith("stitchwort"))


def lib_of(f):
    res = fn["resource"][ft["func"][f]]
    return rt["lib"][res] if res is not None and res >= 0 else None


addrs = sorted({ft["address"][f] for f in range(ft["length"]) if lib_of(f) == own})
chains = {}
for i in range(0, len(addrs), 1500):
    chunk = addrs[i : i + 1500]
    out = subprocess.run(
        ["atos", "-o", o.binary, "-l", "0x100000000", "-i"] + [hex(0x100000000 + a) for a in chunk],
        capture_output=True, text=True, check=True,
    ).stdout
    blocks = [b for b in out.split("\n\n") if b.strip()]
    assert len(blocks) == len(chunk), "atos gave a different number of answers"
    for a, block in zip(chunk, blocks):
        chain = []
        for line in block.strip().splitlines():  # innermost first
            m = re.search(r"\(([a-z_0-9]+\.rs):(\d+)\)\s*$", line)
            if m and m.group(1) in marks:
                chain.append(label(m.group(1), int(m.group(2))))
            elif o.raw and m:
                chain.append(f"{m.group(1)}:{m.group(2)}")
            elif not chain:
                sym = line.split()[0]
                if "mi_" in sym or "rust_alloc" in sym or "rust_dealloc" in sym:
                    chain.append("alloc:" + sym.lstrip("_")[:40])
        chains[a] = chain


def frames(s):
    out = []
    while s is not None:
        f = st["frame"][s]
        lib = lib_of(f)
        if lib == own:
            out.extend(chains[ft["address"][f]])
        else:
            out.append(libs[lib]["name"] if lib is not None else "?")
        s = st["prefix"][s]
    return out or ["(other in binary)"]


stacks = [frames(s) for s in t["samples"]["stack"] if s is not None]
if o.focus:
    stacks = [fs for fs in stacks if any(x == o.focus or x.startswith(o.focus + ":") for x in fs)]
n = len(stacks)
self_c, incl_c = Counter(fs[0] for fs in stacks), Counter(x for fs in stacks for x in set(fs))
print(f"{n} samples")
print("-- self")
for k, c in self_c.most_common(o.top):
    print(f"{100*c/n:5.1f}% {c:6d}  {k}")
print("-- inclusive")
for k, c in incl_c.most_common(o.top):
    print(f"{100*c/n:5.1f}% {c:6d}  {k}")
for group in (o.union or "").split(";"):
    if group:
        want = set(group.split(","))
        u = sum(1 for fs in stacks if want & set(fs))
        print(f"union {100*u/n:5.1f}% {u:6d}  {group}")
