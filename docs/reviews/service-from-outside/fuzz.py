import sys, os, random, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from lib import exchange, honest
port = int(open(sys.argv[1]).read()); rng = random.Random(7777)
ok = b'{"postcode":"EH1 1AA","grams":1000}'
seeds = [b"GET /zones/2 HTTP/1.1\r\nHost: x\r\nAccept: */*\r\n\r\n",
         b"POST /quotes HTTP/1.1\r\nHost: x\r\nContent-Length: 35\r\n\r\n" + ok,
         b"POST /quotes HTTP/1.1\r\nHost: x\r\nTransfer-Encoding: chunked\r\n\r\n10\r\n" + ok[:16] + b"\r\n13\r\n" + ok[16:] + b"\r\n0\r\n\r\n"]
junk = [b"\r", b"\n", b"\r\n", b" ", b"\t", b":", b"\x00", b"\xff", b"0", b"Content-Length: 5\r\n", b"Transfer-Encoding: chunked\r\n", b"%", b";", b",", b"\x0b", b"\x7f", b"{", b'"', b"\\"]
def mutate(d):
    d = bytearray(d)
    for _ in range(rng.randrange(1, 4)):
        k = rng.randrange(6); i = rng.randrange(len(d) + 1)
        if k == 0 and d: d[i % len(d)] = rng.randrange(256)
        elif k == 1: d[i:i] = rng.choice(junk)
        elif k == 2 and d: del d[i % len(d): i % len(d) + rng.randrange(1, 6)]
        elif k == 3: lines = bytes(d).split(b"\r\n"); j = rng.randrange(len(lines)); lines.insert(j, lines[j]); d = bytearray(b"\r\n".join(lines))
        elif k == 4 and d: d[i % len(d)] ^= 0x20
        elif k == 5: lines = bytes(d).split(b"\r\n"); a, b = rng.randrange(len(lines)), rng.randrange(len(lines)); lines[a], lines[b] = lines[b], lines[a]; d = bytearray(b"\r\n".join(lines))
    return bytes(d)
count = collections.Counter(); odd = []
for n in range(600):
    data = mutate(rng.choice(seeds))
    st, cl, raw, secs, hung = exchange(port, data, wait=0.4)
    good, lat = honest(port, 10)
    count[st] += 1
    why = None
    if not good: why = "next caller not answered"
    elif st is not None and st >= 500 and st not in (501, 505): why = "5xx"
    elif st is not None and not cl: why = "left open"
    elif st is None and not hung: why = "closed with no answer"
    elif lat > 1.5: why = "next caller held %.1f s" % lat
    if st == 200 or why:
        open("fuzz/%03d-%s.bin" % (n, st), "wb").write(data)
    if why: odd.append((n, st, why)); print("ODD", n, st, why, flush=True)
print("statuses:", sorted(count.items(), key=lambda kv: str(kv[0])))
print("odd:", odd); print("DONE")
