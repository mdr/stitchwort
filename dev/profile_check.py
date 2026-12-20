#!/usr/bin/env python3
"""Run a command under macOS `sample` from its first instruction (SW-7354).

usage: python3 -I dev/profile_check.py [--seconds N] [--out PATH] [--stdin FILE] COMMAND [ARG...]

Starts COMMAND (in the current directory, its output going to
PATH.cmd.log), attaches `sample <pid> N` the moment it exists, and writes
the report, demangled with `c++filt -n`, to PATH (default
target/profile-check/<command>-<time>.txt under the repository). With
--stdin FILE the child's stdin is read from FILE. Then it
picks the busiest thread (most samples outside waits), writes that thread
alone to PATH.thread.txt and prints dev/sample-top.awk's table for it.
Follow with `task profile:tree -- PATH` for the call tree.

N defaults to 10. If COMMAND is still running when sampling ends it is
stopped with SIGTERM; it is the only process this signals. Works for
`stitchwort check ...` and for a native executable alike.
"""
import os
import subprocess
import sys
import time

here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, here)  # -I leaves the script's own folder off the path
import profile_tree  # noqa: E402


def demangle(text):
    done = subprocess.run(["c++filt", "-n"], input=text, capture_output=True, text=True)
    return done.stdout if done.returncode == 0 and done.stdout else text


def thread_report(text_path, out_path):
    """Write the busiest thread as a report of its own; return its header."""
    threads = profile_tree.read_threads(text_path)
    if not threads:
        return None
    header, total, _ = threads[profile_tree.busiest(threads)]
    src = open(text_path, errors="replace").read().split("\n")
    start = next(i for i, l in enumerate(src) if l.startswith("Call graph:"))
    out, keep = ["Call graph:"], False
    for line in src[start + 1:]:
        if line and not line.startswith(" "):
            break
        if profile_tree.THREAD.match(line):
            keep = line.strip().split(None, 1)[1].strip() == header
        if keep:
            out.append(line)
    open(out_path, "w").write("\n".join(out) + "\n")
    return header


def parse(args):
    seconds, out, stdin = 10, None, None
    while args and args[0] in ("--seconds", "--out", "--stdin"):
        if args[0] == "--seconds":
            seconds = int(args[1])
        elif args[0] == "--out":
            out = args[1]
        else:
            stdin = args[1]
        args = args[2:]
    if not args:
        sys.exit(__doc__)
    if stdin is not None and not os.path.exists(stdin):
        sys.exit(f"--stdin: no such file: {stdin}")
    return seconds, out, stdin, args


def main(argv):
    seconds, out, stdin, args = parse(argv[1:])
    if out is None:
        root = os.path.dirname(here)
        folder = os.path.join(root, "target", "profile-check")
        os.makedirs(folder, exist_ok=True)
        out = os.path.join(folder, f"{os.path.basename(args[0])}-{time.strftime('%H%M%S')}.txt")
    log = open(out + ".cmd.log", "w")
    stdin_file = open(stdin) if stdin is not None else None
    try:
        child = subprocess.Popen(args, stdin=stdin_file, stdout=log, stderr=subprocess.STDOUT)
    finally:
        if stdin_file is not None:
            stdin_file.close()
    raw = out + ".raw"
    try:
        sampled = subprocess.run(
            ["sample", str(child.pid), str(seconds), "-file", raw, "-mayDie"],
            capture_output=True, text=True,
        )
    except BaseException:
        child.terminate()
        raise
    if child.poll() is None:
        child.terminate()
        note = f"stopped {args[0]} after {seconds} s (it was still running)"
    else:
        note = f"{args[0]} exited with status {child.wait()}"
    child.wait()
    print(note)
    print(f"command output: {out}.cmd.log")
    if not os.path.exists(raw):
        sys.exit(f"sample wrote no report: {sampled.stderr.strip() or sampled.stdout.strip()}")
    open(out, "w").write(demangle(open(raw, errors="replace").read()))
    os.remove(raw)
    print(f"report: {out}")
    header = thread_report(out, out + ".thread.txt")
    if header is None:
        sys.exit("the report has no Call graph threads")
    print(f"busiest thread: {header} (its report: {out}.thread.txt)\n")
    sys.stdout.flush()
    sys.exit(subprocess.run(["awk", "-f", os.path.join(here, "sample-top.awk"), out + ".thread.txt"]).returncode)


if __name__ == "__main__":
    main(sys.argv)
