"""What a test run will cost, as far as that is known without building: what
`task test:one` (dev/run-cost) and `task test:ready` (dev/run-test) say before
they start (SW-8942)."""

import json
import os
import re
import runpy
import subprocess
import sys
import tomllib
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


class Timed(float):
    """Seconds, and the day `on` which they were measured (2026-12-29)."""

    def __new__(cls, seconds, on=""):
        self = super().__new__(cls, seconds)
        self.on = on
        return self


def known_times():
    """{test id: Timed} from the main checkout's timings store and this one's,
    whose times go before the main one's, or {}. A test has a time for each tier,
    and the one measured last is taken."""
    common = subprocess.run(
        ["git", "rev-parse", "--git-common-dir"], cwd=ROOT, capture_output=True, text=True
    ).stdout.strip()
    roots = [ROOT]
    if common:
        roots.append(Path(os.path.abspath(ROOT / common)).parent)
    times = {}
    for root in reversed(roots):
        try:
            store = json.loads((root / "target/test-timings.json").read_text())
        except (OSError, ValueError):
            continue
        for test, runs in store.get("tests", store).items():
            if isinstance(runs, dict) and runs:
                if all(isinstance(run, dict) and "time" in run for run in runs.values()):
                    last = max(runs.values(), key=lambda run: run.get("at", ""))
                    times[test] = Timed(last["time"], last.get("at", "")[:10])
    return times


def binaries_of(package):
    """The test binaries of `package`: its tests' and its unit tests'."""
    folder = ROOT / "crates" / package.removeprefix("stitchwort-")
    names = [package.replace("-", "_")] if (folder / "src/lib.rs").is_file() else []
    for path in sorted((folder / "tests").glob("*")):
        if path.suffix == ".rs" or (path / "main.rs").is_file():
            names.append(path.stem)
    return names


def built_for(package, only, units):
    """The test binaries of `package` that a run builds: `only` (cargo's
    `--test`), its unit tests' (`--lib`), or all of them."""
    if units:
        return [package.replace("-", "_")]
    return [only] if only else binaries_of(package)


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


class Unread(Exception):
    """A filter with a part that isn't read here."""


def matcher(argument, whole):
    """Whether a name is one that a predicate of nextest given `argument` takes;
    a plain one is the `whole` name (`binary(tools)`) or a part of it
    (`test(trial)`)."""
    argument = argument.strip()
    if argument.startswith("="):
        return lambda name: name == argument[1:].strip()
    if argument.startswith("/") and argument.endswith("/") and len(argument) > 1:
        try:
            pattern = re.compile(argument[1:-1].replace("\\/", "/"))
        except re.error:
            raise Unread(argument) from None
        return lambda name: pattern.search(name) is not None
    if argument.startswith("~"):
        return lambda name: argument[1:].strip() in name
    if argument.startswith("#") or (whole and re.search(r"[*?\[{]", argument)):
        raise Unread(argument)
    if whole:
        return lambda name: name == argument
    return lambda name: argument in name


PREDICATE = re.compile(r"\s*(package|binary|test|kind|all|none)\(")


def reader(text):
    """The nextest filter `text` as a function of a package, a test binary's
    name and a test's, or [`Unread`]."""
    one_bin = runpy.run_path(str(Path(__file__).with_name("test-one-bin")))
    at = 0

    def take(*words):
        nonlocal at
        while at < len(text) and text[at].isspace():
            at += 1
        for word in words:
            if text.startswith(word, at) and not (word.isalpha() and text[at + len(word) :][:1].isalnum()):
                at += len(word)
                return word
        return None

    def one():
        nonlocal at
        if take("!", "not"):
            inner = one()
            return lambda *test: not inner(*test)
        if take("("):
            inner = either()
            if not take(")"):
                raise Unread(text[at:])
            return inner
        found = PREDICATE.match(text, at)
        if not found:
            raise Unread(text[at:])
        # The argument ends where dev/test-one-bin says.
        name, argument = one_bin["tokenize"](text[at:])[0]
        at = found.end() + len(argument) + 1
        if name in ("all", "none"):
            return lambda *test: name == "all"
        takes = matcher(argument, whole=name != "test")
        if name == "package":
            return lambda package, binary, test: takes(package)
        if name == "binary":
            return lambda package, binary, test: takes(binary)
        if name == "test":
            return lambda package, binary, test: takes(test)
        return lambda package, binary, test: takes(
            "lib" if binary == package.replace("-", "_") else "test"
        )

    def both():
        left = one()
        while word := take("&", "and", "-"):
            left = (lambda a, b, less: lambda *test: a(*test) and b(*test) != less)(
                left, one(), word == "-"
            )
        return left

    def either():
        left = both()
        while take("|", "+", "or"):
            left = (lambda a, b: lambda *test: a(*test) or b(*test))(left, both())
        return left

    whole = either()
    if text[at:].strip():
        raise Unread(text[at:])
    return whole


def picked_by(args):
    """Which tests the nextest arguments `args` pick: a function of a package, a
    test binary's name and a test's, or None where there isn't one filter that
    can be read here."""
    one_bin = runpy.run_path(str(Path(__file__).with_name("test-one-bin")))
    filters = one_bin["filtersets"](args)
    if len(filters) != 1:
        return None
    try:
        return reader(filters[0])
    except Unread:
        return None


# A test whose time limit in .config/nextest.toml is this or more is one that
# checks the whole library or waits for another to, or goes over a corpus.
LONG_LIMIT = 30 * 60
# And one that took this long when last timed is named too.
LONG = 30


def long_filters():
    """The filters of .config/nextest.toml that say which tests take minutes:
    those of the overrides with a limit of [`LONG_LIMIT`], and the heavy set."""
    profiles = tomllib.loads((ROOT / ".config/nextest.toml").read_text())["profile"]
    filters = [profiles["all-heavy"]["default-filter"]]
    for override in profiles["default"]["overrides"]:
        limit = override.get("slow-timeout")
        if limit and int(limit["period"].removesuffix("s")) * limit["terminate-after"] >= LONG_LIMIT:
            filters.append(override["filter"])
    return filters


def marked_long(package, binary, test):
    """Whether .config/nextest.toml has the test as one that takes minutes."""
    global MARKS
    if MARKS is None:
        MARKS = [reader(text) for text in long_filters()]
    return any(mark(package, binary, test) for mark in MARKS)


MARKS = None


def long_ones(tests, times, cold):
    """Of the ids `tests`, those to be told of by name, the longest first: timed
    at [`LONG`] or more, or marked as long and either never timed or, with the
    library's cache `cold`, in need of it. A line, or None."""

    def marked(test):
        suite, name = test.split(" ", 1)
        package, _, binary = suite.partition("::")
        return marked_long(package, binary or package.replace("-", "_"), name)

    found = [
        test
        for test in tests
        if times.get(test, 0) >= LONG or ((test not in times or cold) and marked(test))
    ]
    if not found:
        return None
    found.sort(key=lambda test: -times.get(test, float("inf")))

    def said(test):
        name = test.split(" ", 1)[1]
        if test in times:
            on = getattr(times[test], "on", "")
            return f"{name} ({round(times[test])} s{f' on {on}' if on else ''})"
        return f"{name} (never timed)"

    more = f" and {len(found) - 4} more" if len(found) > 4 else ""
    first = found[0].split(" ", 1)[1]
    return (
        f"MINUTES: {len(found)} of them {'is' if len(found) == 1 else 'are'} long, "
        f"{', '.join(map(said, found[:4]))}{more}; leave out what you didn't mean to run: "
        f"`- test(={first})`"
    )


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
    first = (
        "the first test that needs the library checks what it uses of it, for minutes if all"
        " (task test:warm does it first, with no time limit)"
    )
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
