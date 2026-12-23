#!/usr/bin/env python3
"""Checks each probe with two compilers, and compares verdicts and times.

    python3 dev/compare-probes.py OLD NEW FILE.sw...

OLD and NEW are `stitchwort` binaries: copy OLD somewhere that no build
replaces, since a run takes minutes. Each file is checked by both, with the
equations of its definitions and without (STITCHWORT_NO_EQUATIONS=1), with
no cache. A row is marked:

- REFUSED: OLD checks it and NEW doesn't (an error, or out of time);
- SLOWER: NEW takes over 1.2 times OLD's time and 0.1 s more, in each of
  three runs;
- differs: both refuse it, with different error codes;
- fixed: NEW checks it and OLD doesn't.

Exits 1 if any is REFUSED or SLOWER. The time of a run includes loading std,
about a second. Options: --timeout SECONDS (20), --jobs N (1: files at once,
which makes times noisier), --only on|off (equations).
"""

import argparse
import os
import re
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor

parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
parser.add_argument("old")
parser.add_argument("new")
parser.add_argument("files", nargs="+")
parser.add_argument("--timeout", type=float, default=20)
parser.add_argument("--jobs", type=int, default=1)
parser.add_argument("--only", choices=["on", "off"])
args = parser.parse_args()


def run(binary, path, equations):
    """The verdict (`ok`, `timeout` or the error codes) and the seconds."""
    env = {**os.environ, "STITCHWORT_JOBS": "2"}
    env.pop("STITCHWORT_NO_EQUATIONS", None)
    if not equations:
        env["STITCHWORT_NO_EQUATIONS"] = "1"
    start = time.monotonic()
    try:
        done = subprocess.run(
            [os.path.abspath(binary), "check", "--no-cache", path],
            env=env, capture_output=True, text=True, timeout=args.timeout,
        )
    except subprocess.TimeoutExpired:
        return "timeout", args.timeout
    took = time.monotonic() - start
    if done.returncode == 0:
        return "ok", took
    codes = sorted(set(re.findall(r"\[(E-[A-Z0-9-]+)\]", done.stdout + done.stderr)))
    return " ".join(codes) or f"exit {done.returncode}", took


def slower(old, new):
    return new > 1.2 * old and new > old + 0.1


def compare(job):
    path, equations = job
    (was, before), (now, after) = (run(b, path, equations) for b in (args.old, args.new))
    mark = ""
    if was == "ok" and now != "ok":
        mark = "REFUSED"
    elif was != "ok" and now == "ok":
        mark = "fixed"
    elif was != now:
        mark = "differs"
    elif was != "timeout" and slower(before, after):
        # A busy machine slows a run now and then: the best of three.
        for _ in range(2):
            before = min(before, run(args.old, path, equations)[1])
            after = min(after, run(args.new, path, equations)[1])
        mark = "SLOWER" if slower(before, after) else ""
    name = os.path.basename(path).removesuffix(".sw")
    print(f"{name:45} {'on' if equations else 'off':4} {was:>12} {before:5.1f} {now:>12} {after:5.1f}  {mark}", flush=True)
    return mark


modes = {"on": [True], "off": [False], None: [True, False]}[args.only]
print(f"{'probe':45} {'eqns':4} {'old':>12} {'s':>5} {'new':>12} {'s':>5}")
with ThreadPoolExecutor(args.jobs) as pool:
    marks = list(pool.map(compare, [(f, e) for f in args.files for e in modes]))
bad = sum(m in ("REFUSED", "SLOWER") for m in marks)
print(f"{len(marks)} compared, {bad} refused or slower")
sys.exit(bool(bad))
