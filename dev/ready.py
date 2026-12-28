"""A compiler that is already built, named on a command line as PATH or
PATH=STD: what `dev/wrong-arms` and `dev/steps-compare` take."""

import os
import sys
from pathlib import Path


def compiler(text):
    """The compiler's absolute path, and the environment to run it in. Its
    library is STD, else the folder `std` beside it, else the one it finds."""
    path, _, std = text.partition("=")
    path = Path(path).resolve()
    if not (path.is_file() and os.access(path, os.X_OK)):
        sys.exit(f"no compiler at {path}")
    std = Path(std).resolve() if std else path.parent / "std"
    env = {**os.environ, "STITCHWORT_JOBS": "2"}
    if std.is_dir():
        env["STITCHWORT_STD_DIR"] = str(std)
    elif "=" in text:
        sys.exit(f"no library at {std}")
    return path, env
