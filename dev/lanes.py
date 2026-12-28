"""What dev/lane-check, lane-ready, lane-close and batch-state share: where a
lane's things are, git, and the build of its compiler.

- LANE_SCRATCH_ROOT is the folder that holds the lanes' scratch folders. The
  one of SW-1234 is lane-1234 in it. There is no default: it belongs to a
  session.
- LANES_DIR holds what the checkouts share: the build queue (dev/build-slot),
  the saved shell (dev/lane-shell) and the last batch's facts
  (dev/batch-state). By default it is `lanes` in the common git folder.
"""

import os
import re
import shutil
import subprocess
import sys
from pathlib import Path

DEV = Path(__file__).resolve().parent
ROOT = DEV.parent
STD = "crates/elab/src/std"
# The build that a baseline is made with too (dev/build-base).
COMPILER_BUILD = ["cargo", "build", "--release", "-p", "stitchwort-cli", "-p", "stitchwort-standalone"]
LANE_FOLDER = re.compile(r"lane-(\d+)[a-z0-9]*(-review)?")


class Refused(Exception):
    """Why a command won't do what it was asked."""


def git(folder, *args, check=True):
    done = subprocess.run(["git", "-C", str(folder), *args], capture_output=True, text=True)
    if check and done.returncode != 0:
        raise Refused(f"git {' '.join(args)} in {folder}: {done.stderr.strip() or done.stdout.strip()}")
    return done.stdout.rstrip("\n") if done.returncode == 0 else None


def common_dir(folder=ROOT):
    return Path(git(folder, "rev-parse", "--path-format=absolute", "--git-common-dir"))


def lanes_dir():
    return Path(os.environ.get("LANES_DIR") or common_dir() / "lanes")


def ticket_number(text):
    found = re.fullmatch(r"(?:SW-)?(\d+)", text, re.I)
    if not found:
        raise Refused(f"`{text}` is no ticket: give it as SW-1234")
    return found[1]


def scratch_root(given=None):
    root = given or os.environ.get("LANE_SCRATCH_ROOT")
    if not root:
        raise Refused("where the scratch folders are isn't known: set LANE_SCRATCH_ROOT")
    root = Path(root)
    if not root.is_dir():
        raise Refused(f"the scratch root {root} is no folder")
    return root.resolve()


def crate_packages(root=ROOT):
    """The name of each crate's package, by its folder's name."""
    found = {}
    for manifest in sorted((root / "crates").glob("*/Cargo.toml")):
        name = re.search(r'^name\s*=\s*"([^"]+)"', manifest.read_text(), re.M)
        found[manifest.parent.name] = name[1]
    return found


def uncommitted(folder, untracked=True):
    """The lines of `git status` for what isn't committed."""
    how = "all" if untracked else "no"
    return git(folder, "status", "--porcelain", f"--untracked-files={how}").splitlines()


def copy(source, target):
    """Copies a file or a folder, sharing the disk space where macOS can."""
    if sys.platform == "darwin":
        if subprocess.run(["/bin/cp", "-c", "-R", str(source), str(target)],
                          stderr=subprocess.DEVNULL).returncode == 0:
            return
    if source.is_dir():
        shutil.copytree(source, target, symlinks=True, dirs_exist_ok=True)
    else:
        shutil.copy2(source, target)


def release_dir(folder):
    return folder / "target" / os.environ.get("CARGO_BUILD_TARGET", "") / "release"


def compiler_dir(folder, scratch):
    return scratch / f"compiler-{git(folder, 'rev-parse', '--short=10', 'HEAD')}"


def keep_compiler(folder, scratch):
    """Copies the compiler just built in `folder`, its runtime library and the
    standard library it goes with to a folder of the scratch folder named for
    the commit. One that is there stays as it is: macOS kills a program whose
    file is written over."""
    target = compiler_dir(folder, scratch)
    if target.exists():
        return target
    making = scratch / f"{target.name}.making-{os.getpid()}"
    making.mkdir()
    for name in ("stitchwort", "libstitchwort_standalone.a"):
        copy((release_dir(folder) / name).resolve(), making / name)
    copy(folder / STD, making / "std")
    making.rename(target)
    return target
