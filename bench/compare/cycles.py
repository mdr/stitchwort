"""Cycles, instructions and peak memory of the comparison programs: Lean, and
one or more stitchwort builds, ordinary and --optimize.

Run through `task bench:cycles` (see README.md), under a quiet window. Each
program is built once per build, then run `--runs` times, the runners taking
turns within each round so that a busy spell falls on all alike. Each figure is
the least of the runs, with the null program's (the startup) taken off cycles
and instructions. Every run's output must equal expected.txt. macOS only
(/usr/bin/time -l).
"""

import argparse
import datetime
import importlib.util
import os
import platform
import re
import shlex
import sys
import tomllib
from pathlib import Path

# Load compare.py by path: under `python3 -I` the script's directory is not on
# sys.path.
_spec = importlib.util.spec_from_file_location("compare", Path(__file__).resolve().parent / "compare.py")
compare = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(compare)

OUT = compare.ROOT / "target" / "cycles"
WRAPPER = ["/usr/bin/time", "-l"]
# What a run is measured by: a key, the line of `time -l` that gives it, and
# the table's title.
METRICS = [
    ("cycles", "cycles elapsed", "Cycles, net of startup"),
    ("instructions", "instructions retired", "Instructions retired, net of startup"),
    ("memory", "maximum resident set size", "Peak memory (startup not taken off)"),
]


def parse_time(text):
    """{metric: value} from macOS `/usr/bin/time -l`; a metric it lacks is absent."""
    found = {}
    for key, label, _ in METRICS:
        match = re.search(rf"(\d+)\s+{label}", text)
        if match:
            found[key] = int(match.group(1))
    return found


def select(config, names, sets):
    """The programs to run, null first: those named, or those with a Lean side
    in `sets` (all sets if none), each with its plain twin, which the
    like-for-like mean needs."""
    if not names:
        names = [
            n for n, e in config.items()
            if not compare.is_twin(n) and (not sets or e.get("set", "core") in sets)
        ]
        names += [n + "-plain" for n in names if n + "-plain" in config]
    return ["null"] + [n for n in names if n != "null"]


def measure(programs, kinds, commands, runs):
    """({(program, kind): {metric: least}}, errors). `commands` maps
    (program, kind) to a shell command; a pair that fails once is dropped."""
    best, errors = {}, {}
    for program in programs:
        for i in range(runs):
            for kind in kinds:
                key = (program.name, kind)
                if key not in commands or key in errors:
                    continue
                done = compare.run_wrapped(program, commands[key], WRAPPER)
                got = parse_time(done.stderr.decode(errors="replace"))
                if done.returncode != 0:
                    errors[key] = f"exit {done.returncode}"
                elif done.stdout != program.expected:
                    errors[key] = "output differs from expected.txt"
                elif len(got) != len(METRICS):
                    errors[key] = "no counts from /usr/bin/time -l"
                else:
                    best[key] = {m: min(v, best.get(key, got)[m]) for m, v in got.items()}
        print(f"measured {program.name}", flush=True)
    return {k: v for k, v in best.items() if k not in errors}, errors


def report(programs, kinds, best):
    """The three tables, with the means of the cycle and instruction ratios."""
    styles = {p.name: p.style for p in programs if p.name != "null"}
    sets = {p.name: p.set for p in programs if p.name != "null"}
    stitch = [k for k in kinds if k != "lean"]
    out = []
    for metric, _, title in METRICS:
        rows, ratios = [], {}
        for name in sets:
            net = {}
            for kind in kinds:
                if (name, kind) in best:
                    startup = 0 if metric == "memory" else best.get(("null", kind), {}).get(metric, 0)
                    net[kind] = max(best[name, kind][metric] - startup, 0)
            cells = [name, compare.style_cell(styles, name)]
            for kind in kinds:
                if kind not in net:
                    cells.append("-")
                    continue
                cell = f"{net[kind] / 2**20:.0f} MB" if metric == "memory" else compare.fmt_count(net[kind])
                if kind != "lean" and net.get("lean"):
                    ratios.setdefault(name, {})[kind] = net[kind] / net["lean"]
                    cell += f" ({net[kind] / net['lean']:.2f}x)"
                cells.append(cell)
            rows.append("| " + " | ".join(cells) + " |")
        head = ["Program", "style"] + kinds
        out.append(f"**{title}**\n\n" + "\n".join(
            ["| " + " | ".join(head) + " |", "|---|---|" + "---:|" * len(kinds)] + rows))
        if metric != "memory" and "lean" in kinds:
            columns = [(k, f"{k} / Lean") for k in stitch]
            out.append(compare.geomean_lines(ratios, sets, styles, columns))
    return "\n\n".join(out)


def parse_builds(specs):
    """[(label, path)] of the --sw arguments, `LABEL=PATH` or a bare PATH."""
    builds = []
    for spec in specs:
        label, eq, path = spec.partition("=")
        if not eq:
            label, path = "sw", spec
        if label == "lean" or label in (b[0] for b in builds):
            sys.exit(f"--sw: give each build its own label, not {label!r}")
        sw = Path(path).resolve()
        if not (sw.parent / "libstitchwort_standalone.a").exists():
            sys.exit(f"--sw: no libstitchwort_standalone.a beside {sw}, which build --native links")
        builds.append((label, sw))
    return builds


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("--sw", action="append", required=True, metavar="[LABEL=]PATH", help="a stitchwort binary beside its runtime library; repeat to compare compilers")
    parser.add_argument("--optimize", choices=["both", "yes", "no"], default="both", help="build with --optimize, without, or both (default)")
    parser.add_argument("--set", action="append", choices=compare.SETS, help="only the programs of one set (repeat for more)")
    parser.add_argument("--runs", type=int, default=5, help="runs per program and runner; the least is reported (default 5)")
    parser.add_argument("--build-only", action="store_true", help="build and stop: do this before booking a quiet window")
    parser.add_argument("names", nargs="*", help="programs to run (default: all with a Lean side)")
    opts = parser.parse_args()
    if opts.runs < 1:
        sys.exit("--runs must be at least 1")
    if platform.system() != "Darwin":
        sys.exit("needs macOS /usr/bin/time -l")
    builds = parse_builds(opts.sw)
    config = tomllib.loads((compare.HERE / "programs.toml").read_text())
    unknown = [n for n in opts.names if n not in config]
    if unknown:
        sys.exit(f"unknown program(s) {unknown}; known: {', '.join(config)}")
    programs = [compare.Program(n, config[n]) for n in select(config, opts.names, opts.set)]
    if not opts.names:
        programs = [p for p in programs if p.name == "null" or p.lean_file.exists()]
    if not opts.build_only and not os.environ.get("QUIET_WINDOW"):
        print("warning: no quiet window, so cycles are not to be trusted. On a shared machine:\n"
              "  dev/quiet ask LANE 10 && dev/quiet run LANE -- task bench:cycles -- ...", flush=True)

    commands, errors, kinds = {}, {}, ["lean"]
    _, lean_error = compare.build_lean(programs, {})
    if lean_error:
        sys.exit(lean_error)
    for program in programs:
        command = program.command("lean", None)
        if command and compare.have("lake"):
            commands[program.name, "lean"] = command
    flags = {"yes": [True], "no": [False], "both": [False, True]}[opts.optimize]
    for label, sw in builds:
        for optimize in flags:
            kind = label + ("+opt" if optimize else "")
            kinds.append(kind)
            for program in programs:
                program.native_exe = OUT / "bin" / kind / program.name
                extra = ["--native"] + (["--optimize"] if optimize else []) + ["--cache-dir", str(OUT / f"cache-{label}")]
                print(f"building {program.name} / {kind}", flush=True)
                _, error = program.build_native(sw, extra)
                if error:
                    errors[program.name, kind] = "native build failed: " + error
                else:
                    commands[program.name, kind] = shlex.join([str(program.native_exe), *program.args])
    best = {}
    if not opts.build_only:
        best, run_errors = measure(programs, kinds, commands, opts.runs)
        errors.update(run_errors)
        md = report(programs, kinds, best)
        md = (f"commit {compare.git_commit()}, {platform.node()}, least of {opts.runs}\n\n" + md
              + "\n\nBuilds: " + ", ".join(f"{label} {sw}" for label, sw in builds))
        stamp = datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H%M%S")
        OUT.mkdir(parents=True, exist_ok=True)
        (OUT / f"{stamp}.md").write_text(md + "\n")
        runs = {f"{p}|{k}": v for (p, k), v in best.items()}
        compare.save_json(OUT / f"{stamp}.json", {"runs": opts.runs, "least": runs})
        print(f"\n{md}\n\nWrote {OUT / stamp}.md and .json")
    for (name, kind), error in errors.items():
        print(f"FAILED {name} / {kind}: {error}")
    sys.exit(1 if errors else 0)


if __name__ == "__main__":
    main()
