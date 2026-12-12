#!/usr/bin/env python3
"""Where a native executable of bench/compare spends its time, by perf (SW-6653).

    nix develop .#compare -c python3 -I dev/perf_buckets.py NAME... [--freq 1999]

For each program: builds the native executable (`stitchwort build --native`),
samples it with `perf record -e cpu-clock:u` (user space only, so it works
with perf_event_paranoid=2, where samply does not), and sorts each sample's
symbol into one of six buckets by the rules in BUCKETS (first match wins).
Prints the shares and the five largest symbols. Self time only (no call
graph). Not samply: the symbols and the buckets differ from SW-2296's
(dev/profile_top.py), so shares are close to, not equal to, its.
"""
import argparse, os, re, subprocess, sys, tomllib
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "bench" / "compare"))
import compare  # noqa: E402

SW = ROOT / "target/bench/x86_64-unknown-linux-musl/release/stitchwort"

# (bucket, regex on the symbol name), first match wins. The mapping is the
# whole method: change a rule here to move a symbol.
BUCKETS = [
    # effect runtime: the loop, resumptions, handler state, unwinding
    ("effect runtime", r"^(rt_loop|rt_resume|rt_text_fold)$|^sw_(eff_|resume_|state_step|unwind)|stitchwort_rt::effect::"),
    # generated code: a compiled body is named after its definition
    ("generated code", r"#\d+$|/value$|^cross_|^sw_cross_"),
    # freeing: mimalloc free, refcount drops, drop glue, release
    ("freeing", r"^_?mi_(free|page_free|theap_free|free_generic)|\bfree\b|drop_glue|::drop\b|drop_slow|take_children|^sw_(release|drop|cell_free|regs_free|free)|^sw_dec"),
    # allocating: mimalloc malloc, constructors, new cells and registers
    ("allocating", r"malloc|calloc|zalloc|^_?mi_(heap|theap|page|segment|arena|os|alloc|realloc|new|bin)|__rust_alloc|alloc::alloc|^sw_(ctor|cell_new|regs_new|empty_cell)|RawVec|Vec<.*>::(with_capacity|reserve|grow)"),
    # apply and closures: calls of unknown functions, partial applications
    ("apply/closures", r"^apply\d+$|^sw_(apply|closure|pap|static_closure|global|unary)|::apply|Fun>?::(new|call)|stitchwort_rt::(fun|closure)"),
]
OTHER = "other runtime"


def bucket(sym):
    for name, rx in BUCKETS:
        if re.search(rx, sym):
            return name
    return OTHER


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("names", nargs="+")
    ap.add_argument("--freq", type=int, default=1999)
    ap.add_argument("--out", type=Path, default=ROOT / "target" / "perf-buckets")
    o = ap.parse_args()
    config = tomllib.loads((ROOT / "bench/compare/programs.toml").read_text())
    o.out.mkdir(parents=True, exist_ok=True)
    for name in o.names:
        p = compare.Program(name, config[name])
        exe = o.out / name
        target = str(ROOT / p.target) if p.is_file else p.target
        cwd = ROOT if p.is_file else ROOT / "aoc"
        subprocess.run([str(SW), "build", "--native", target, "-o", str(exe)], cwd=cwd, check=True)
        data = o.out / f"{name}.data"
        stdin = open(p.input, "rb") if p.input else subprocess.DEVNULL
        subprocess.run(["perf", "record", "-q", "-F", str(o.freq), "-e", "cpu-clock:u", "-o", str(data), "--", str(exe), *p.args],
                       stdin=stdin, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, check=True)
        out = subprocess.run(["perf", "script", "-i", str(data), "-F", "ip,sym"], capture_output=True, text=True, check=True).stdout
        syms = Counter((l.strip().split(None, 1) + ["[unknown]"])[1] for l in out.splitlines() if l.strip())
        total = sum(syms.values())
        shares = Counter()
        for s, n in syms.items():
            shares[bucket(s)] += n
        print(f"\n== {name}: {total} samples at {o.freq} Hz (~{total / o.freq:.1f} s of user time)")
        for b in [b for b, _ in BUCKETS] + [OTHER]:
            print(f"  {b:16} {100 * shares[b] / total:5.1f}%")
        print("  top five symbols:")
        for s, n in syms.most_common(5):
            print(f"    {100 * n / total:5.1f}%  [{bucket(s)}] {s[:90]}")


main()
