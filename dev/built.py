"""When a binary under target/release was built, and which of its sources are
newer: what `dev/example-run` and `dev/run-test` ask before they trust one.

The rule is cargo's own: a source written after cargo last began to compile
the binary (the `invoked.timestamp` beside its fingerprint) isn't in it. The
sources are those rustc listed for the binary and for the workspace crates it
links (their `.d` files, so files read with `include_str!` count), with each
crate's Cargo.toml and build.rs and the workspace's Cargo.lock. The standard
library isn't among them: it is read when the compiler runs.
"""

import os
import re
import tomllib
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


def workspace_crates(package, dev):
    """`package` and the workspace crates it depends on; with `dev`, by its
    own dev-dependencies too."""
    found, waiting = set(), [(package, dev)]
    while waiting:
        name, with_dev = waiting.pop()
        manifest = ROOT / "crates" / name.removeprefix("stitchwort-") / "Cargo.toml"
        if name in found or not manifest.is_file():
            continue
        found.add(name)
        table = tomllib.loads(manifest.read_text())
        for part in [table, *table.get("target", {}).values()]:
            kinds = ["dependencies", "build-dependencies"] + ["dev-dependencies"] * with_dev
            for kind in kinds:
                for key, value in part.get(kind, {}).items():
                    renamed = isinstance(value, dict) and value.get("package")
                    waiting.append((renamed or key, False))
    return found


def listed(dep_info):
    """The files one of rustc's `.d` files lists."""
    files = set()
    for line in dep_info.read_text().splitlines():
        if line.endswith(":") and not line.startswith("#"):
            # `include_str!("../../docs/syntax.md")` is listed with its `..`.
            files.add(Path(os.path.normpath(ROOT / line[:-1].replace("\\ ", " "))))
    return files


def newer_sources(binary, package, dev):
    """The sources of `binary`, built from `package`, that are newer than it,
    with paths from the root of the checkout."""
    release = binary.parent.parent if binary.parent.name == "deps" else binary.parent
    crates = workspace_crates(package, dev)
    built = binary.stat().st_mtime
    # `release/stitchwort` is a link to `release/deps/stitchwort-DIGEST`.
    links = (release / "deps").glob(f"{binary.name}-*")
    linked = next((link for link in links if link.samefile(binary)), binary)
    digest = linked.name.rpartition("-")[2]
    stamp = release / ".fingerprint" / f"{package}-{digest}" / "invoked.timestamp"
    if stamp.is_file():
        built = min(built, stamp.stat().st_mtime)
    files = {ROOT / "Cargo.lock"}
    own = binary.with_name(binary.name + ".d")
    if binary.parent.name == "deps" and own.is_file():
        files |= listed(own)
    for name in crates:
        folder = ROOT / "crates" / name.removeprefix("stitchwort-")
        files |= {folder / "Cargo.toml", folder / "build.rs"}
        for dep_info in (release / "deps").glob(f"*{name.replace('-', '_')}-*.d"):
            files |= listed(dep_info)
    newer = [
        file
        for file in files
        if file.is_file() and file.stat().st_mtime > built
    ]
    return sorted(str(file.relative_to(ROOT)) for file in newer if file.is_relative_to(ROOT))


def code_only(newer):
    """`newer`, the sources a binary lacks, without the documents: the compiler
    has some of docs/ in it (the list of variables, the entries of the codes),
    and none decides what a check says. A line about these if they are all."""
    code = [file for file in newer if not file.startswith("docs/")]
    if newer and not code:
        return [], f"only the manual changed since it was built ({named(newer)}): used as it is"
    return code, None


def named(files):
    """A few of `files`, for a message."""
    more = f" and {len(files) - 3} more" if len(files) > 3 else ""
    return ", ".join(files[:3]) + more


def owner_of(binary, digest):
    """The package whose test binary `binary` is, with `digest` at the end of its
    name, by the build folder it is in; `None` if that doesn't say."""
    for folder in (binary.parent.parent / ".fingerprint").glob(f"*-{digest}"):
        if any(folder.glob("test-*")):
            return folder.name.removesuffix(f"-{digest}")
    return None


def candidates(name, package):
    """The builds of the test binary `name`, newest first, each with its
    package."""
    release = ROOT / "target" / os.environ.get("CARGO_BUILD_TARGET", "") / "release"
    found = []
    for path in (release / "deps").glob(f"{name}-*"):
        if not re.fullmatch(r"[0-9a-f]{16}", path.name.removeprefix(f"{name}-")):
            continue
        owner = owner_of(path, path.name[-16:])
        if owner and package in (None, owner):
            found.append((path, owner))
    return sorted(found, key=lambda f: f[0].stat().st_mtime, reverse=True)
