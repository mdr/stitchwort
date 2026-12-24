import socket, sys, time, subprocess, random
port = int(open(sys.argv[1]).read()); pid = open(sys.argv[2]).read().strip(); minutes = int(sys.argv[3])
rng = random.Random(7777)
def req():
    k = rng.randrange(6)
    if k == 0: return b"GET /zones/%d HTTP/1.1\r\nHost: x\r\n\r\n" % rng.randrange(1, 5)
    if k == 1: return b"GET /nowhere HTTP/1.1\r\nHost: x\r\n\r\n"
    pc = rng.choice(["EH1 1AA", "IV27 4AA", "ZE1 0AA", "ROCKALL"]); g = rng.choice([0, 10, 1000, 29999, 40000])
    body = ('{"postcode":"%s","grams":%d}' % (pc, g)).encode()
    if k == 2: body = body[:-3]
    return b"POST /quotes HTTP/1.1\r\nHost: x\r\nContent-Length: %d\r\n\r\n" % len(body) + body
def sample():
    rss = subprocess.run(["ps", "-o", "rss=", "-p", pid], capture_output=True, text=True).stdout.strip()
    fds = subprocess.run(["lsof", "-nP", "-p", pid], capture_output=True, text=True).stdout.count("\n") - 1
    return rss, fds
start = time.time(); n = 0; bad = 0; nextmin = 0
print("minute requests rss_kb open_files failures", flush=True)
while True:
    el = time.time() - start
    if el >= nextmin * 60:
        r, f = sample(); print(nextmin, n, r, f, bad, flush=True); nextmin += 1
        if nextmin > minutes: break
    try:
        s = socket.create_connection(("127.0.0.1", port), timeout=10); s.sendall(req())
        data = b""
        while True:
            c = s.recv(65536)
            if not c: break
            data += c
        s.close()
        if not data.startswith(b"HTTP/1.1 "): bad += 1
    except OSError: bad += 1
    n += 1
print("DONE", flush=True)
