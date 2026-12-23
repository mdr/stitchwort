"""What a signal does to a built Stitchwort program, for ../running-a-service.md.

    python3 -I signals.py DIR

DIR holds `echo-service` and `failing`, built from the .sw files beside this
script. Each case starts a program, waits a second, reads what has reached its
standard output so far, sends a signal, and reports the exit status and what
arrived after the signal.
"""
import os, signal, subprocess, sys, tempfile, time

def case(name, argv, sig, to_file, feed=None):
    out = tempfile.TemporaryFile() if to_file else subprocess.PIPE
    child = subprocess.Popen(argv, stdin=subprocess.PIPE, stdout=out, stderr=subprocess.PIPE)
    if feed:
        child.stdin.write(feed)
        child.stdin.flush()
    time.sleep(1.0)
    if to_file:
        before = os.pread(out.fileno(), 65536, 0)
    else:
        os.set_blocking(child.stdout.fileno(), False)
        before = child.stdout.read() or b""
        os.set_blocking(child.stdout.fileno(), True)
    started = time.monotonic()
    child.send_signal(sig)
    try:
        child.wait(timeout=5)
        took = "%.0f ms" % ((time.monotonic() - started) * 1000)
    except subprocess.TimeoutExpired:
        child.kill()
        child.wait()
        took = "not ended after 5 s; killed"
    after = os.pread(out.fileno(), 65536, len(before)) if to_file else child.stdout.read()
    print(f"{name}: status {child.returncode} ({took}); before the signal {before!r}; "
          f"after {after!r}; stderr {child.stderr.read()!r}")

folder = sys.argv[1]
for sig in (signal.SIGTERM, signal.SIGINT, signal.SIGHUP):
    for to_file in (False, True):
        where = "file" if to_file else "pipe"
        case(f"{sig.name}, computing, output to a {where}", [f"{folder}/failing", "forever"], sig, to_file)
        case(f"{sig.name}, waiting for input, output to a {where}", [f"{folder}/echo-service"], sig, to_file, b"one\n")
