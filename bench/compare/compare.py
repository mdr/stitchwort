"""Stitchwort against CPython, PyPy and Lean: check answers, then time.

Run through compare.sh (see README.md). Every runner of a program is run once
on its input and its standard output compared with expected.txt byte for
byte; only runners that match are timed, with hyperfine.
"""

import argparse
import datetime
import json
import math
import os
import platform
import re
import shlex
import shutil
import subprocess
import sys
import tempfile
import time
import tomllib
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
OUT = ROOT / "target" / "compare"

# Column order of the table. `js` and `jit` only run with --all.
RUNNERS = ["run", "native", "js", "jit", "cpython", "pypy", "lean", "lean-run"]
OPTIONAL = {"js", "jit"}

# `set` in programs.toml: the original ten programs are "core", the programs
# added to catch over-fitting to them are "wide", and the second comparison
# set (docs/proposals/lean-benchmarks.md) is "general". Their geometric means
# are reported apart so the core ten's history stays comparable.
SETS = ["core", "wide", "general"]

# A program named <other> plus one of these is another way of writing <other>
# on our side, or <other> against a Lean program on another structure: "-hash"
# for a hash map, which Stitchwort doesn't have, "-array" for arrays where ours
# uses lists. It is in no set's or style's mean.
TWIN_SUFFIXES = ("-plain", "-mechanical", "-specialised", "-hash", "-array")


def is_twin(name):
    return name.endswith(TWIN_SUFFIXES)


def is_mixed(style):
    """Whether a "ours/theirs" style pairs two different kinds of code."""
    ours, theirs = style.split("/")
    return ours != theirs


def lean_exe_name(module):
    """The `lean_exe` lakefile.toml builds from a module such as Compare.Scan."""
    lakefile = tomllib.loads((HERE / "lean" / "lakefile.toml").read_text())
    for exe in lakefile.get("lean_exe", []):
        if exe.get("root") == module:
            return exe["name"]
    raise ValueError(f"no lean_exe with root {module!r} in lean/lakefile.toml")


def camel(name):
    return "".join(part.capitalize() for part in name.split("-"))


def scaled_input(name, entry):
    """Write the scaled copy of a program's `source` file, once per run, and
    return its path. `scale` says how the file grows by `repeat`:
      lines    the whole file, repeated
      messages the rules (text before the first blank line) once, the rest repeated
      join0    the one-line file repeated with "0" between copies
      tile     a grid of lines, repeated `repeat` times across and down
    """
    text = (ROOT / entry["source"]).read_text().strip("\n")
    repeat = entry["repeat"]
    scale = entry["scale"]
    if scale == "lines":
        out = "\n".join([text] * repeat)
    elif scale == "messages":
        rules, messages = text.split("\n\n")
        out = rules + "\n\n" + "\n".join([messages] * repeat)
    elif scale == "join0":
        out = "0".join([text] * repeat)
    elif scale == "tile":
        rows = [line * repeat for line in text.split("\n")]
        out = "\n".join(rows * repeat)
    else:
        raise ValueError(f"{name}: unknown scale {scale!r}")
    path = OUT / "inputs" / f"{name}.txt"
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(out + "\n")
    return path


class Program:
    def __init__(self, name, entry):
        self.name = name
        if "source" in entry:
            self.input = scaled_input(name, entry)
        else:
            self.input = ROOT / entry["input"] if "input" in entry else None
        self.args = entry.get("args", [])
        self.set = entry.get("set", "core")
        if self.set not in SETS:
            raise ValueError(f"{name}: unknown set {self.set!r}; known: {', '.join(SETS)}")
        # What kind of code each side is, ours/theirs: P plain, E effects or
        # a monad, L library (README.md, "Styles").
        self.style = entry.get("style", "")
        if not re.fullmatch("[PEL]/[PEL]", self.style):
            raise ValueError(f'{name}: style must be ours/theirs from P, E, L (such as "E/E"), not {self.style!r}')
        self.target = entry["stitchwort"]
        self.dir = HERE / name
        self.expected = (self.dir / "expected.txt").read_bytes()
        self.is_file = self.target.endswith(".sw")
        self.python = self.dir / "main.py"
        # `lean` names another entry's Lean program, for two entries to share.
        if "lean" in entry:
            module = entry["lean"]
            self.lean_exe = lean_exe_name(module)
            self.lean_file = (HERE / "lean" / Path(*module.split("."))).with_suffix(".lean")
        else:
            self.lean_exe = name.replace("-", "_")
            self.lean_file = HERE / "lean" / "Compare" / (camel(name) + ".lean")
        self.native_exe = OUT / "bin" / name

    def command(self, runner, sw):
        """The shell command for a runner, or None if the program has none."""
        args = " ".join(shlex.quote(a) for a in self.args)
        # `--` keeps the program's arguments from being read as options.
        sw_args = f"-- {args}" if args else ""
        if self.is_file:
            where, target = ROOT, shlex.quote(str(ROOT / self.target))
        else:
            where, target = ROOT / "aoc", shlex.quote(self.target)
        in_dir = f"cd {shlex.quote(str(where))} && "
        sw = shlex.quote(str(sw))
        if runner == "run":
            return f"{in_dir}{sw} run --machine {target} {sw_args}"
        if runner == "js":
            return f"{in_dir}{sw} run --js {target} {sw_args}"
        if runner == "jit":
            return f"{in_dir}{sw} run --native {target} {sw_args}"
        if runner == "native":
            return f"{shlex.quote(str(self.native_exe))} {args}"
        if runner in ("cpython", "pypy"):
            if not self.python.exists():
                return None
            exe = "python3" if runner == "cpython" else "pypy3"
            return f"{exe} {shlex.quote(str(self.python))} {args}"
        if not self.lean_file.exists():
            return None
        if runner == "lean":
            exe = HERE / "lean" / ".lake" / "build" / "bin" / self.lean_exe
            return f"{shlex.quote(str(exe))} {args}"
        if runner == "lean-run":
            return f"lean --run {shlex.quote(str(self.lean_file))} {args}"
        raise ValueError(runner)

    def build_native(self, sw, flags=("--native",)):
        """Build the native executable; returns (seconds, error or None)."""
        self.native_exe.parent.mkdir(parents=True, exist_ok=True)
        target = str(ROOT / self.target) if self.is_file else self.target
        cwd = ROOT if self.is_file else ROOT / "aoc"
        start = time.monotonic()
        done = subprocess.run(
            [str(sw), "build", *flags, target, "-o", str(self.native_exe)],
            cwd=cwd, capture_output=True, text=True,
        )
        seconds = time.monotonic() - start
        if done.returncode != 0:
            return seconds, (done.stderr or done.stdout).strip()[-400:]
        return seconds, None


def run_once(program, command):
    """(stdout bytes, seconds, return code, stderr tail) of one run."""
    stdin = open(program.input, "rb") if program.input else subprocess.DEVNULL
    start = time.monotonic()
    done = subprocess.run(command, shell=True, stdin=stdin, capture_output=True)
    seconds = time.monotonic() - start
    if program.input:
        stdin.close()
    return done.stdout, seconds, done.returncode, done.stderr.decode(errors="replace")[-300:]


def parse_instructions(text, system):
    """Instructions retired from a tool's stderr, or None.

    macOS `/usr/bin/time -l` prints "  123456  instructions retired".
    Linux `perf stat -x,` prints "123456,,instructions,..." (the count is
    "<not counted>" or "<not supported>" when the kernel won't say).
    """
    for line in text.splitlines():
        if system == "Darwin" and line.rstrip().endswith("instructions retired"):
            digits = line.split()[0]
            return int(digits) if digits.isdigit() else None
        if system == "Linux":
            fields = line.split(",")
            if len(fields) > 2 and fields[0].strip().isdigit() and fields[2].startswith("instructions"):
                return int(fields[0])
    return None


def instructions_wrapper(system):
    """The argv prefix that reports instructions retired, or None if this
    machine can't (no `perf` on Linux, or another OS)."""
    if system == "Darwin" and Path("/usr/bin/time").exists():
        return ["/usr/bin/time", "-l"]
    if system == "Linux" and have("perf"):
        return ["perf", "stat", "-e", "instructions", "-x,"]
    return None


def run_wrapped(program, command, wrapper):
    """One run of a shell command on the program's input under `wrapper`."""
    stdin = open(program.input, "rb") if program.input else subprocess.DEVNULL
    try:
        return subprocess.run(wrapper + ["sh", "-c", command], stdin=stdin, capture_output=True)
    finally:
        if program.input:
            stdin.close()


def run_counted(program, command):
    """(instructions retired or None, stdout bytes, return code) of one run
    of a command (children included), counted by the platform's wrapper.
    The wrapper reports on stderr, so stdout is the program's own."""
    system = platform.system()
    wrapper = instructions_wrapper(system)
    if wrapper is None:
        return None, b"", 0
    done = run_wrapped(program, command, wrapper)
    return parse_instructions(done.stderr.decode(errors="replace"), system), done.stdout, done.returncode


def count_instructions(program, command):
    """Instructions retired by one run of a command, or None. Run apart from
    hyperfine, once, since the count is stable."""
    return run_counted(program, command)[0]


def geomean(values):
    return math.exp(sum(math.log(v) for v in values) / len(values))


# The columns of the mean tables: a key of the ratios and its heading. Set
# means cover every column; the style means and the like-for-like core mean
# are about pairs with Lean, so leave out "cpython".
COLUMNS = (("cpython", "native / CPython"), ("lean", "native / Lean"))


def mean_row(label, ratios, names, columns):
    cells = []
    for key, _ in columns:
        values = [ratios[n][key] for n in names if key in ratios.get(n, {})]
        cells.append(f"{geomean(values):.2f}x ({len(values)} programs)" if values else "-")
    return "| " + " | ".join([label] + cells) + " |"


def mean_table(head, rows, columns):
    head = [head] + [heading for _, heading in columns]
    return "\n".join(["| " + " | ".join(head) + " |", "|---|" + "---:|" * len(columns)] + rows)


def like_for_like(sets, styles):
    """(rows the core mean takes when only like-for-like pairs count, the
    swaps made, the programs left out). A mixed core program is replaced by
    its plain twin where that is like for like."""
    names, swapped, dropped = [], [], []
    for name, of_set in sets.items():
        if of_set != "core" or name == "null" or is_twin(name):
            continue
        twin = name + "-plain"
        if not is_mixed(styles[name]):
            names.append(name)
        elif twin in styles and not is_mixed(styles[twin]):
            names.append(twin)
            swapped.append(f"{twin} for {name}")
        else:
            dropped.append(name)
    return names, swapped, dropped


def geomean_lines(ratios, sets, styles=None, columns=COLUMNS):
    """Markdown of the geometric means over the core programs, the wide ones,
    the general ones if any, and core with wide. `ratios` is
    {program: {column: x}} (a pair missing where a runner was skipped or
    failed), `sets` {program: set}. A mean covers the programs that have the
    pair, and the row says how many; twins are in none.

    With `styles` ({program: "ours/theirs"}) also the core mean over
    like-for-like rows, a mean per set and style over like-for-like rows, and
    the mixed rows, which no style mean takes."""
    counted = {n: s for n, s in sets.items() if not is_twin(n) and n != "null"}
    groups = [("core", ["core"]), ("wide", ["wide"])]
    if "general" in counted.values():
        groups.append(("general", ["general"]))
    groups.append(("all (core and wide)", ["core", "wide"]))
    rows = [mean_row(label, ratios, [n for n, s in counted.items() if s in members], columns)
            for label, members in groups]
    if styles is None:
        return mean_table("Geometric mean", rows, columns)
    against_lean = [c for c in columns if c[0] != "cpython"]
    names, swapped, dropped = like_for_like(sets, styles)
    if names:
        # A column for CPython has no like-for-like reading.
        lean_only = {n: {k: v for k, v in ratios.get(n, {}).items() if k != "cpython"} for n in names}
        rows.append(mean_row("core, like for like", lean_only, names, columns))
    out = mean_table("Geometric mean", rows, columns)
    notes = []
    if swapped:
        notes.append("Like for like takes " + ", ".join(swapped) + ".")
    if dropped:
        notes.append("Left out of it for want of a like-for-like row: " + ", ".join(dropped) + ".")
    by_style = {}
    for name, of_set in counted.items():
        if not is_mixed(styles[name]):
            by_style.setdefault((SETS.index(of_set), styles[name]), []).append(name)
    style_rows = [mean_row(f"{SETS[index]} {style}", ratios, members, against_lean)
                  for (index, style), members in sorted(by_style.items())
                  if any(key in ratios.get(n, {}) for n in members for key, _ in against_lean)]
    if style_rows:
        notes.append(mean_table("Like for like, by set and style", style_rows, against_lean))
    mixed = [f"{n} ({styles[n]})" for n in counted if is_mixed(styles[n]) and ratios.get(n)]
    if mixed:
        notes.append("Mixed, listed and in no style mean: " + ", ".join(mixed) + ".")
    return "\n\n".join([out] + notes)


def style_cell(styles, name):
    style = styles[name]
    return f"{style} mixed" if is_mixed(style) else style


def twin_lines(timings, startup):
    """Markdown rows of the twin ratios (native, net of startup), or None.

    A program `X` with a `X-plain` or `X-mechanical` twin gets a row:
      backend gap      X-plain / Lean's X: the same plain algorithm, ours against Lean's compiler;
      abstraction tax  X / X-plain: the idiomatic program against the plain one, both ours;
      handlers' share  X / X-mechanical: what removing the handlers by hand buys;
      left over        X-mechanical / X-plain: the tax that is not the handlers.
    A cell is `-` where a timing is missing."""
    def net(name, runner="native"):
        result = timings.get(name, {}).get(runner)
        if result is None:
            return None
        value = result["median"] - startup.get(runner, 0.0)
        return value if value > 0 else None

    def ratio(a, b):
        return f"{a / b:.2f}x" if a is not None and b is not None else "-"

    head = ["Twins (native)", "backend gap: plain / Lean", "abstraction tax: original / plain",
            "handlers' share: original / mechanical", "left over: mechanical / plain"]
    rows = []
    for name in timings:
        if not (f"{name}-plain" in timings or f"{name}-mechanical" in timings):
            continue
        original, plain, mechanical = net(name), net(f"{name}-plain"), net(f"{name}-mechanical")
        rows.append("| " + " | ".join([name, ratio(plain, net(name, "lean")), ratio(original, plain),
                                       ratio(original, mechanical), ratio(mechanical, plain)]) + " |")
    if not rows:
        return None
    return "\n".join(["| " + " | ".join(head) + " |", "|---|" + "---:|" * (len(head) - 1)] + rows)


def fmt_count(n):
    if n is None:
        return "n/a"
    for unit, size in (("G", 1e9), ("M", 1e6), ("k", 1e3)):
        if n >= size:
            return f"{n / size:.2f} {unit}"
    return str(n)


def instruction_table(counts, order, shown, styles=None):
    """(markdown rows, ratios) of instructions retired net of the null
    program's, with the same ratios as the time table."""
    ratios = {}
    startup = counts.get("null", {})
    head = ["Program (instructions)"] + (["style"] if styles else []) + shown + ["run / CPython", "native / CPython", "native / Lean"]
    lines = ["| " + " | ".join(head) + " |", "|---|" + "---:|" * (len(head) - 1)]
    for name in order:
        cells, net = [], {}
        for runner in shown:
            n = counts[name].get(runner)
            if n is None:
                cells.append("n/a" if runner in counts[name] else "-")
                continue
            net[runner] = max(n - (startup.get(runner) or 0), 0)
            cells.append(fmt_count(net[runner]))

        def ratio(a, b):
            if a in net and b in net and net[b] > 0:
                return f"{net[a] / net[b]:.2f}x"
            return "-"

        ratios[name] = pair_ratios(net)
        lines.append("| " + " | ".join([name] + ([style_cell(styles, name)] if styles else []) + cells + [ratio("run", "cpython"), ratio("native", "cpython"), ratio("native", "lean")]) + " |")
    lines.append("| " + " | ".join(["startup"] + ([""] if styles else []) + [fmt_count(startup.get(r)) if r in startup else "-" for r in shown] + ["", "", ""]) + " |")
    return "\n".join(lines), ratios


def pair_ratios(net):
    """The headline ratios of one program's net values, where both exist."""
    return {
        pair: net["native"] / net[pair]
        for pair in ("cpython", "lean")
        if "native" in net and pair in net and net[pair] > 0
    }


def have(tool):
    return shutil.which(tool) is not None


def build_lean(programs, built):
    lean_dir = HERE / "lean"
    if not (have("lake") and any(p.lean_file.exists() for p in programs)):
        return None, "lake not on PATH" if not have("lake") else None
    exes = list(dict.fromkeys(p.lean_exe for p in programs if p.lean_file.exists()))
    start = time.monotonic()
    done = subprocess.run(["lake", "build", *exes], cwd=lean_dir, capture_output=True, text=True)
    seconds = time.monotonic() - start
    if done.returncode != 0:
        return seconds, "lake build failed: " + (done.stderr or done.stdout).strip()[-400:]
    built["lean"] = seconds
    return seconds, None


def check_all(programs, runners, sw, skip=frozenset()):
    """Run every runner once; returns {(program, runner): (status, seconds, note)}.

    `skip` names (program, runner) pairs an earlier partial result already
    timed; they are taken as ok without being run again.
    """
    results = {}
    builds = {}
    pending = [p for p in programs if any((p.name, r) not in skip for r in runners)]
    lean_seconds, lean_error = build_lean(pending, builds)
    for program in programs:
        for runner in runners:
            key = (program.name, runner)
            if key in skip:
                results[key] = ("ok", 0.0, "")
                continue
            command = program.command(runner, sw)
            if command is None:
                results[key] = ("SKIP", 0, "no port")
                continue
            line = lambda: print(f"  {program.name:14} {runner:9} {results[key][0]:5} {results[key][1]:7.2f} s  {results[key][2]}", flush=True)
            tool = {"cpython": "python3", "pypy": "pypy3", "lean-run": "lean"}.get(runner)
            if tool and not have(tool):
                results[key] = ("SKIP", 0, f"{tool} not on PATH")
                line()
                continue
            if runner == "lean" and lean_error:
                results[key] = ("FAIL", 0, lean_error)
                line()
                continue
            if runner == "native":
                seconds, error = program.build_native(sw)
                if error:
                    results[key] = ("FAIL", seconds, "native build failed: " + error)
                    line()
                    continue
                builds[f"native:{program.name}"] = seconds
            stdout, seconds, code, stderr = run_once(program, command)
            if code != 0:
                results[key] = ("FAIL", seconds, f"exit {code}: {stderr.strip()}")
            elif stdout != program.expected:
                results[key] = ("FAIL", seconds, "output differs from expected.txt")
            else:
                results[key] = ("ok", seconds, "")
            line()
    return results, builds


def hyperfine(program, runners, runs, scratch):
    """Time the runners of one program; {runner: hyperfine's result dict}."""
    json_path = scratch / f"{program.name}.json"
    cmd = ["hyperfine", "--warmup", "1", "--runs", str(runs), "--export-json", str(json_path)]
    cmd += ["--input", str(program.input)] if program.input else ["--input", "null"]
    for runner in runners:
        cmd += ["--command-name", runner, program.command(runner, SW[0])]
    subprocess.run(cmd, check=True, stdout=subprocess.DEVNULL)
    return {r["command"]: r for r in json.loads(json_path.read_text())["results"]}


def fmt(seconds):
    if seconds is None:
        return "-"
    if seconds < 1:
        return f"{seconds * 1000:.0f} ms"
    return f"{seconds:.2f} s"


def table(timings, startup, order, shown, styles=None):
    """(markdown rows, ratios): medians net of startup, ratios, and a * on wide spreads."""
    ratios = {}
    head = ["Program"] + (["style"] if styles else []) + shown + ["run / CPython", "native / CPython", "native / Lean"]
    lines = ["| " + " | ".join(head) + " |", "|---|" + "---:|" * (len(head) - 1)]
    for name in order:
        cells, net = [], {}
        for runner in shown:
            result = timings[name].get(runner)
            if result is None:
                cells.append("-")
                continue
            base = startup.get(runner, 0.0)
            value = max(result["median"] - base, 0.0)
            net[runner] = value
            spread = (result["max"] - result["min"]) / result["median"] if result["median"] else 0
            cells.append(fmt(value) + (" *" if spread > 0.05 else ""))

        def ratio(a, b):
            if a in net and b in net and net[b] > 0:
                return f"{net[a] / net[b]:.2f}x"
            return "-"

        ratios[name] = pair_ratios(net)
        lines.append("| " + " | ".join([name] + ([style_cell(styles, name)] if styles else []) + cells + [ratio("run", "cpython"), ratio("native", "cpython"), ratio("native", "lean")]) + " |")
    start = ["startup"] + ([""] if styles else []) + [fmt(startup.get(r)) for r in shown] + ["", "", ""]
    lines.append("| " + " | ".join(start) + " |")
    return "\n".join(lines), ratios


def git_commit():
    return subprocess.run(["git", "rev-parse", "--short", "HEAD"], cwd=ROOT, capture_output=True, text=True).stdout.strip()


def gather_versions():
    versions = {}
    for tool, flag in [("python3", "--version"), ("pypy3", "--version"), ("lean", "--version"), ("hyperfine", "--version")]:
        if have(tool):
            versions[tool] = subprocess.run([tool, flag], capture_output=True, text=True).stdout.strip().splitlines()[0]
    return versions


def save_json(path, data):
    """Write `data` as JSON atomically: a temp file beside the target, then a
    rename, so a stop mid-write never leaves a truncated result behind."""
    path.parent.mkdir(parents=True, exist_ok=True)
    fd, tmp = tempfile.mkstemp(dir=path.parent, prefix=path.name + ".", suffix=".tmp")
    try:
        with os.fdopen(fd, "w") as f:
            f.write(json.dumps(data, indent=1))
        os.replace(tmp, path)
    except BaseException:
        Path(tmp).unlink(missing_ok=True)
        raise


def load_partial(path, commit, any_commit):
    """(timings, instructions, builds) of an earlier partial result.

    Only a partial result from this commit describes this code, so another
    commit's numbers are refused unless `any_commit`: they would mix runs of
    different builds. A finished result is refused too, since it has nothing
    left to continue.
    """
    if not path.exists():
        sys.exit(f"--resume: no such file: {path}")
    try:
        data = json.loads(path.read_text())
    except (OSError, json.JSONDecodeError) as error:
        sys.exit(f"--resume: cannot read {path}: {error}")
    if not isinstance(data, dict) or not data.get("partial"):
        sys.exit(f'--resume: {path} is not a partial result (no "partial": true)')
    meta = data.get("meta", {})
    old = meta.get("commit")
    if old != commit and not any_commit:
        sys.exit(
            f"--resume: {path} was made at commit {old or 'unknown'}, but this checkout is at {commit}; "
            "numbers from another commit describe other code (pass --resume-any-commit to use them anyway)"
        )
    return data.get("timings", {}), data.get("instructions", {}), meta.get("builds", {})


SW = [None]


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--sw", required=True, type=Path, help="the stitchwort binary (with the native feature)")
    parser.add_argument("--check", action="store_true", help="only check the answers, don't time")
    parser.add_argument("--runs", type=int, default=5, help="hyperfine runs per command (3 for anything over 30 s)")
    parser.add_argument("--all", action="store_true", help="also time run --js and run --native (the JIT)")
    parser.add_argument("--instructions", action="store_true", help="also report instructions retired, one run per program and runner after timing (macOS /usr/bin/time -l, Linux perf stat); steadier than wall time on a busy machine")
    parser.add_argument("--runners", help="comma-separated runners to use, e.g. native,cpython,pypy,lean (default: all but js and jit)")
    parser.add_argument("--resume", type=Path, metavar="PATH", help="continue a stopped run from its partial JSON (a target/compare/*.json with \"partial\": true); programs and runner pairs already timed there are kept")
    parser.add_argument("--resume-any-commit", action="store_true", help="with --resume, accept a partial result made at a different commit")
    parser.add_argument("names", nargs="*", help="programs to run (default: all)")
    opts = parser.parse_args()
    SW[0] = opts.sw.resolve()
    # Chosen now, not at the end: a run that stops still leaves its partial
    # result under the name the finished one would have.
    stamp = datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H%M%S") + "-" + platform.node().split(".")[0]
    commit = git_commit()
    load = list(os.getloadavg())

    config = tomllib.loads((HERE / "programs.toml").read_text())
    unknown = [n for n in opts.names if n not in config]
    if unknown:
        sys.exit(f"unknown program(s) {unknown}; known: {', '.join(config)}")
    names = opts.names or list(config)
    # The null program goes first and is always run: it is the startup row.
    names = ["null"] + [n for n in names if n != "null"]
    programs = [Program(n, config[n]) for n in names]
    runners = [r for r in RUNNERS if opts.all or r not in OPTIONAL]
    if opts.runners:
        wanted = opts.runners.split(",")
        bad = [r for r in wanted if r not in RUNNERS]
        if bad:
            sys.exit(f"unknown runner(s) {bad}; known: {', '.join(RUNNERS)}")
        runners = [r for r in RUNNERS if r in wanted]

    if opts.resume:
        resumed_timings, resumed_counts, resumed_builds = load_partial(opts.resume, commit, opts.resume_any_commit)
        resumed_timings = {
            n: {r: t for r, t in rs.items() if r in runners}
            for n, rs in resumed_timings.items() if n in names
        }
        resumed_timings = {n: rs for n, rs in resumed_timings.items() if rs}
        resumed_counts = {
            n: {r: c for r, c in rs.items() if r in resumed_timings.get(n, {})}
            for n, rs in resumed_counts.items()
        } if opts.instructions else {}
        resumed_counts = {n: rs for n, rs in resumed_counts.items() if rs}
    else:
        resumed_timings, resumed_counts, resumed_builds = {}, {}, {}
    done = {(n, r) for n, rs in resumed_timings.items() for r in rs}

    print("Checking answers against expected.txt:")
    if done:
        print(f"{len(done)} runner pair(s) already timed in {opts.resume}: keeping them, checking and timing the rest")
    results, builds = check_all(programs, runners, SW[0], skip=done)
    failed = [k for k, v in results.items() if v[0] == "FAIL"]
    print(f"{sum(v[0] == 'ok' for v in results.values())} ok, "
          f"{sum(v[0] == 'SKIP' for v in results.values())} skipped, {len(failed)} failed")
    if opts.check:
        sys.exit(1 if failed else 0)

    if not have("hyperfine"):
        sys.exit("hyperfine is not on PATH: run inside `nix develop .#compare`")
    OUT.mkdir(parents=True, exist_ok=True)
    # A resumed program's native build was not remade, so its time is the
    # one recorded in the partial's meta.
    builds = {k: v for k, v in {**resumed_builds, **builds}.items() if k == "lean" or k.removeprefix("native:") in names}
    meta = {"commit": commit, "host": platform.node(), "versions": gather_versions(), "load": load, "builds": builds}
    if opts.instructions:
        meta["instructions_note"] = "instructions retired by one run, startup not subtracted"
    timings = {n: dict(rs) for n, rs in resumed_timings.items()}
    counts = {n: dict(rs) for n, rs in resumed_counts.items()}
    out_json = OUT / f"{stamp}.json"
    print(f"Partial results go to {out_json} as each program finishes", flush=True)
    with tempfile.TemporaryDirectory() as scratch:
        for program in programs:
            timed = timings.setdefault(program.name, {})
            ok = [r for r in runners if results[(program.name, r)][0] == "ok" and (program.name, r) not in done]
            wrong = [r for r in runners if results[(program.name, r)][0] == "FAIL"]
            if wrong:
                print(f"{program.name}: not timing {', '.join(wrong)} (wrong answer or failed)")
            for runner in ok:
                # One hyperfine call per runner: a slow one gets fewer runs.
                runs = 3 if results[(program.name, runner)][1] > 30 else opts.runs
                print(f"timing {program.name} / {runner} ({runs} runs)", flush=True)
                timed.update(hyperfine(program, [runner], runs, Path(scratch)))
                if opts.instructions:
                    counts.setdefault(program.name, {})[runner] = count_instructions(program, program.command(runner, SW[0]))
            if ok:
                save_json(out_json, {"meta": meta, "timings": timings, **({"instructions": counts} if opts.instructions else {}), "partial": True})

    startup = {r: t["median"] for r, t in timings.get("null", {}).items()}
    shown = [r for r in runners if any(r in timings[n] for n in timings)]
    order = [n for n in names if n != "null"]
    sets = {p.name: p.set for p in programs}
    styles = {p.name: p.style for p in programs}
    md, time_ratios = table(timings, startup, order, shown, styles)
    md += "\n\n" + geomean_lines(time_ratios, {n: sets[n] for n in order}, styles)
    twins = twin_lines(timings, startup)
    if twins:
        md += "\n\n" + twins
    if opts.instructions:
        for name in order:
            counts.setdefault(name, {})
        if instructions_wrapper(platform.system()) is None:
            md += "\n\nInstructions retired: n/a (needs macOS /usr/bin/time or Linux perf)"
        else:
            rows, instruction_ratios = instruction_table(counts, order, shown, styles)
            md += "\n\n" + rows + "\n\n" + geomean_lines(instruction_ratios, {n: sets[n] for n in order}, styles)
    if builds:
        md += "\n\nBuild times (not in the run times): " + ", ".join(f"{k} {v:.1f} s" for k, v in builds.items())
    if failed:
        md += "\n\nNot timed: " + ", ".join(f"{p}/{r}" for p, r in failed)
    save_json(out_json, {"meta": meta, "timings": timings, **({"instructions": counts} if opts.instructions else {})})
    (OUT / f"{stamp}.md").write_text(md + "\n")
    print()
    print(md)
    print(f"\nWrote {out_json} and .md")
    sys.exit(1 if failed else 0)


if __name__ == "__main__":
    main()
