"""What a test run will cost, as far as that is known without building: what
`task test:one` (dev/run-cost) and `task test:ready` (dev/run-test) say before
they start (SW-8942)."""

import json
import os
import re
import runpy
import subprocess
import sys
from pathlib import Path

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
import built  # noqa: E402

ROOT = built.ROOT
# What a check of the library depends on, as the key of its cache entries says.
COMPILER = ["syntax", "core", "elab", "driver"]
LIBRARY = ROOT / "crates/elab/src/std"
# The packages whose tests load the library through those caches.
USES_LIBRARY = {f"stitchwort-{name}" for name in ["cli", "driver", "lsp", "native", "rt"]}


def known_times():
    """{test id: seconds} from the first timings store found, this checkout's
    or the main one's, or {}."""
    common = subprocess.run(
        ["git", "rev-parse", "--git-common-dir"], cwd=ROOT, capture_output=True, text=True
    ).stdout.strip()
    roots = [ROOT]
    if common:
        roots.append(Path(os.path.abspath(ROOT / common)).parent)
    for root in roots:
        try:
            store = json.loads((root / "target/test-timings.json").read_text())
        except (OSError, ValueError):
            continue
        return {
            test: min(run["time"] for run in runs.values())
            for test, runs in store.get("tests", store).items()
            if isinstance(runs, dict)
            and runs
            and all(isinstance(run, dict) and "time" in run for run in runs.values())
        }
    return {}


def binaries_of(package):
    """The test binaries of `package`: its tests' and its unit tests'."""
    folder = ROOT / "crates" / package.removeprefix("stitchwort-")
    names = [package.replace("-", "_")] if (folder / "src/lib.rs").is_file() else []
    for path in sorted((folder / "tests").glob("*")):
        if path.suffix == ".rs" or (path / "main.rs").is_file():
            names.append(path.stem)
    return names


def tests_of(binary):
    """The names of the tests in `binary`, or None if it can't be run."""
    try:
        listed = subprocess.run(
            [str(binary), "--list", "--format", "terse"], capture_output=True, text=True, timeout=30
        )
    except (OSError, subprocess.TimeoutExpired):
        return None
    lines = listed.stdout.splitlines()
    return [line.removesuffix(": test") for line in lines if line.endswith(": test")]


def matcher(argument):
    """Whether a name is one that nextest's `test(argument)` takes, or None for
    a form not read here."""
    argument = argument.strip()
    if argument.startswith("="):
        return lambda name: name == argument[1:].strip()
    if argument.startswith("/") and argument.endswith("/") and len(argument) > 1:
        try:
            pattern = re.compile(argument[1:-1].replace("\\/", "/"))
        except re.error:
            return None
        return lambda name: pattern.search(name) is not None
    if argument.startswith("#"):
        return None
    return lambda name: argument.removeprefix("~") in name


def picked_by(args):
    """Which test names the nextest arguments `args` pick in the binaries they
    are for: a function, or None where the filter isn't one `… & …` of
    packages, binaries and tests."""
    one_bin = runpy.run_path(str(Path(__file__).with_name("test-one-bin")))
    filters = one_bin["filtersets"](args)
    if len(filters) != 1:
        return None
    predicates = one_bin["tokenize"](filters[0])
    rest = filters[0]
    for name, argument in predicates:
        if name not in ("package", "binary", "test"):
            return None
        rest = rest.replace(f"{name}({argument})", "", 1)
    if rest.strip(" \n\t()&"):
        return None
    tests = [matcher(argument) for name, argument in predicates if name == "test"]
    if None in tests:
        return None
    return lambda name: all(test(name) for test in tests)


def crates(files):
    """The crates that `files`, paths from the root, are the sources of. A
    test's own file is no reason to build anything but the test."""
    found = {f.split("/")[1] for f in files if f.startswith("crates/") and "/tests/" not in f}
    return sorted(found)


def to_build(name, package, newer):
    """What building the test binary `name` takes; `newer` is None if there is
    none yet."""
    if newer is None:
        return f"{name} ({package}) isn't built yet"
    if not newer:
        return None
    of = crates(newer)
    needs = f"compiles {', '.join(of)} and what uses them" if of else "only the test itself"
    first = sorted(newer, key=lambda f: "/tests/" in f)
    return f"{name} ({package}) has to be built again, {needs}: {built.named(first)}"


def how_many(tests, times, stale):
    """`tests`: the ids of the tests that will run."""
    timed = [times[test] for test in tests if test in times]
    said = f"{len(tests)} test{'' if len(tests) == 1 else 's'}"
    if stale:
        said += " (as last built)"
    if not timed:
        return f"{said}, never timed (task test:inventory times them)" if tests else said
    said += f", {max(1, round(sum(timed)))} s in all when last timed"
    if len(timed) < len(tests):
        said += f" without {len(tests) - len(timed)} never timed"
    return said


def library(packages):
    """What is known of the tests' caches of the library: a line if they are
    cold, None if they look full, or if the tests of `packages` don't use them."""
    if not USES_LIBRARY.intersection(packages):
        return None
    full = [path.stat().st_mtime for path in (ROOT / "target/test-std-cache").rglob("*.done")]
    first = "the first test that needs the library checks what it uses of it, for minutes if all"
    if not full:
        return f"the tests' cache of the library is empty: {first}"
    sources = [p for name in COMPILER for p in (ROOT / "crates" / name / "src").rglob("*.rs")]
    sources += LIBRARY.rglob("*.sw")
    newer = sorted(
        str(path.relative_to(ROOT)) for path in sources if path.stat().st_mtime > max(full)
    )
    if not newer:
        return None
    return f"the tests' cache of the library is older than {built.named(newer)}: {first}"


def say(*lines):
    for line in lines:
        if line:
            print(f"cost: {line}", file=sys.stderr, flush=True)
