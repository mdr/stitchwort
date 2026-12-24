import sys, os, socket, time, threading, struct, subprocess
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from lib import honest
port = int(open(sys.argv[1]).read()); pid = open(sys.argv[2]).read().strip()
def conn(): return socket.create_connection(("127.0.0.1", port), timeout=5)
def fds(): return subprocess.run(["lsof", "-nP", "-p", pid], capture_output=True, text=True).stdout.count("\n") - 1
def report(name, held, extra=""):
    print("%-34s honest caller answered=%s after %.1f s %s" % (name, held[0], held[1], extra), flush=True)
half = b"POST /quotes HTTP/1.1\r\nHost: x\r\nContent-Le"
# a) half a request, then silence
a = conn(); a.sendall(half); time.sleep(0.3); h = honest(port, 120); a.settimeout(3)
try: got = a.recv(4096)
except OSError as e: got = repr(e).encode()
report("half request, then silence", h, "| attacker got " + repr(got[:40])); a.close()
# b) a byte a second
b = conn(); stop = False
def drip():
    data = b"POST /quotes HTTP/1.1\r\nHost: x\r\nContent-Length: 35\r\n\r\n" + b'{"postcode":"EH1 1AA","grams":1000}'
    for i in range(len(data)):
        if stop: return
        try: b.sendall(data[i:i+1])
        except OSError: return
        time.sleep(1)
t = threading.Thread(target=drip); t.start(); time.sleep(0.3); h = honest(port, 120); stop = True; t.join(); report("a byte a second", h); b.close()
# c) whole request, never reads, never closes
c = conn(); c.sendall(b"GET /zones/2 HTTP/1.1\r\nHost: x\r\n\r\n"); time.sleep(0.05); h = honest(port, 120); report("never reads the answer", h)
# c2) the same, and keeps sending after the request
c2 = conn(); c2.sendall(b"GET /zones/2 HTTP/1.1\r\nHost: x\r\n\r\n"); stop = False
def flood():
    while not stop:
        try: c2.sendall(b"x" * 1000)
        except OSError: return
        time.sleep(0.05)
t = threading.Thread(target=flood); t.start(); time.sleep(0.05); h = honest(port, 120); stop = True; t.join(); report("never reads, keeps sending", h); c.close(); c2.close()
# d) resets part-way
d = conn(); d.sendall(half); d.setsockopt(socket.SOL_SOCKET, socket.SO_LINGER, struct.pack("ii", 1, 0)); time.sleep(0.1); d.close(); h = honest(port, 120); report("resets part-way", h)
# d2) resets before accept, 50 times
for i in range(50):
    d = conn(); d.setsockopt(socket.SOL_SOCKET, socket.SO_LINGER, struct.pack("ii", 1, 0)); d.close()
h = honest(port, 120); report("50 resets before accept", h)
# e) three silent connections ahead
idle = [conn() for i in range(3)]; time.sleep(0.2); h = honest(port, 200); report("3 silent connections ahead", h)
for s in idle: s.close()
# f) 500 opened and left
before = fds(); opened = []; failed = 0; t0 = time.time()
for i in range(500):
    try:
        s = socket.socket(); s.settimeout(0.5); s.connect(("127.0.0.1", port)); opened.append(s)
    except OSError: failed += 1
print("500 opened and left: %d connected, %d refused or timed out, in %.1f s; server open files %d -> %d" % (len(opened), failed, time.time() - t0, before, fds()), flush=True)
h = honest(port, 40); report("behind them (gave up at 40 s)", h)
for s in opened: s.close()
t1 = time.time(); h = honest(port, 300); report("after they all hang up", h, "| server open files %d" % fds())
print("DONE", flush=True)
