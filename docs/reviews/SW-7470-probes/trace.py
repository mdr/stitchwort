#!/usr/bin/env python3
"""trace.py EXE STDIN OUT WINDOWS WINDOW GAP_MS [ARGS...]

An exact instruction trace of sampled windows of a run (macOS): debugserver
starts the program, lets it run GAP_MS, stops it, single-steps the busiest
thread for WINDOW instructions noting each program counter, and repeats.
OUT gets JSON: the slide, and per window the list of counters."""
import json, re, socket, subprocess, sys, time, os, random
DS = "/Library/Developer/CommandLineTools/Library/PrivateFrameworks/LLDB.framework/Versions/A/Resources/debugserver"
exe, stdin, out, windows, window, gap = sys.argv[1:7]
windows, window, gap = int(windows), int(window), float(gap) / 1000
port = random.randint(20000, 60000)
p = subprocess.Popen([DS, f"--stdin-path={stdin}", "--stdout-path=/dev/null", f"localhost:{port}", "--", exe, *sys.argv[7:]],
                     stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
for _ in range(100):
    try:
        s = socket.create_connection(("localhost", port)); break
    except OSError: time.sleep(0.05)
s.setsockopt(socket.IPPROTO_TCP, socket.TCP_NODELAY, 1)
buf = b""
def recv(timeout=None):
    global buf
    s.settimeout(timeout)
    while True:
        m = re.search(rb"\$([^#]*)#..", buf)
        if m:
            buf = buf[m.end():]
            if m[1][:1] == b"O" and m[1] != b"OK": continue
            return m[1].decode("latin1")
        d = s.recv(65536)
        if not d: raise EOFError
        buf += d
def send(x): s.sendall(b"$" + x.encode() + b"#%02x" % (sum(x.encode()) & 255))
def ask(x): send(x); return recv(10)
s.sendall(b"+"); ask("QStartNoAckMode"); s.sendall(b"+")
images = lambda: json.loads(ask('jGetLoadedDynamicLibrariesInfos:{"fetch_all_solibs":true}').replace("}]", "}") if False else unescape(ask('jGetLoadedDynamicLibrariesInfos:{"fetch_all_solibs":true}')))
def unescape(t): return re.sub(r"\}(.)", lambda m: chr(ord(m[1]) ^ 0x20), t, flags=re.S)
def pc_of(r):
    m = re.search(r";20:([0-9a-f]{16})", r)
    return int.from_bytes(bytes.fromhex(m[1]), "little")
result, started = [], time.time()
slide = None
try:
    for w in range(windows):
        send("c"); time.sleep(gap); s.sendall(b"\x03")
        r = recv(20)
        if r[0] in "WX": break
        if slide is None:
            raw = unescape(ask('jGetLoadedDynamicLibrariesInfos:{"fetch_all_solibs":true}'))
            slide = min(i["load_address"] for i in json.loads(raw)["images"] if i["pathname"].endswith(os.path.basename(exe))) - 0x100000000
        # the busiest thread: the one the most windows would find in our own code; ask for all
        ths = [t["tid"] for t in json.loads(unescape(ask("jThreadsInfo")))]
        tid = max(ths) if len(ths) > 1 else ths[0]
        pcs = []
        for _ in range(window):
            r = ask(f"vCont;s:{tid:x}")
            if r[0] in "WX": break
            pcs.append(pc_of(r))
        result.append(pcs)
finally:
    json.dump({"slide": slide, "threads": len(ths), "windows": result}, open(out, "w"))
    try: send("k")
    except OSError: pass
    p.kill()
n = sum(map(len, result))
print(f"{exe}: {len(result)} windows, {n} steps, {time.time()-started:.1f} s")
