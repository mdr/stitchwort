# fuzz.py SEED COUNT [small]: random requests, valid and broken, as "label TAB hex" lines.
# A case is one or two requests built from a grammar, then (two times in three) damaged.
import random, sys
seed, count = int(sys.argv[1]), int(sys.argv[2])
small = len(sys.argv) > 3
r = random.Random(seed)
GOOD = [b"a", b"parcels", b"0", b"%2F", b"..", b".", b"", b"caf%C3%A9", b"a%20b", b"x;y", b"%41"]
SEGS = GOOD * 6 + [b"%00", b"%zz", b"%FF"]
def target():
    kind = r.random()
    t = b"/" + b"/".join(r.choice(SEGS) for _ in range(r.randint(0, 3 if small else 5)))
    if r.random() < 0.3: t += b"?" + b"&".join(r.choice([b"a=1", b"b", b"c=%26", b"=", b"d=e=f", b"%", b"g=+"]) for _ in range(r.randint(0, 3)))
    if kind < 0.08: t = r.choice([b"http://h", b"https://h:8", b"HTTP://u@h", b"http://h?q"]) + t
    if kind > 0.97: t = r.choice([b"*", b"h:443", b"/a#b", b"/\xff", b"/ a"])
    return t
def header():
    name = r.choice([b"Accept", b"X-A", b"user-agent", b"Connection", b"Connection", b"Cookie", b"X_b", b"Accept", b"X-A"] * 6 + [b"Expect"])
    value = r.choice([b"*/*", b"close", b"keep-alive", b"a, Close", b"", b"x y", b"caf\xc3\xa9", b"\tz "])
    return name + r.choice([b": ", b":", b":\t"]) + value
def chunked(body):
    out = b""
    while body:
        n = r.randint(1, len(body))
        out += r.choice([b"%x", b"%X", b"0%x"]) % n + b"\r\n" + body[:n] + b"\r\n"; body = body[n:]
    return out + r.choice([b"0", b"0", b"00"]) + b"\r\n\r\n"
def request():
    method = r.choice([b"GET", b"GET", b"POST", b"PUT", b"HEAD", b"DELETE", b"OPTIONS", b"PATCH", b"get", b"M-SEARCH"])
    version = r.choice([b"HTTP/1.1"] * 16 + [b"HTTP/1.0", b"HTTP/1.0", b"HTTP/2.0"])
    hs = [header() for _ in range(r.randint(0, 2 if small else 4))]
    body = bytes(r.choice(b"abc{}\"\r\n0123456789") for _ in range(r.randint(0, 12 if small else 40)))
    kind = r.random()
    if kind < 0.35: body = b""; framing = []
    elif kind < 0.65: framing = [b"Content-Length: %d" % len(body)]
    elif kind < 0.72: framing = [b"Content-Length: %d" % len(body)] * 2
    else: framing = [b"Transfer-Encoding: " + r.choice([b"chunked", b"Chunked", b"chunked "])]; body = chunked(body)
    hs += framing
    if r.random() < 0.95: hs.append(b"Host: " + r.choice([b"a", b"example.com:8080"]))
    r.shuffle(hs)
    lead = b"\r\n" if r.random() < 0.05 else b""
    return lead + method + b" " + target() + b" " + version + b"\r\n" + b"".join(h + b"\r\n" for h in hs) + b"\r\n" + body
JUNK = [b"\r", b"\n", b"\r\n", b" ", b"\t", b":", b"\x00", b"\xff", b"0", b"Content-Length: 3\r\n", b"Transfer-Encoding: chunked\r\n",
        b"Host: b\r\n", b";", b"%", b"/", b"A" * 50, b"f" * 9, b"\r\n\r\n", b"Content-Length: 2000000\r\n", b" x: y\r\n"]
def damage(data):
    for _ in range(r.randint(1, 3)):
        at = r.randint(0, len(data)); kind = r.randint(0, 6)
        if kind == 0: data = data[:at] + r.choice(JUNK) + data[at:]
        elif kind == 1: data = data[:at] + data[at + r.randint(1, 3):]
        elif kind == 2 and data: at = min(at, len(data) - 1); data = data[:at] + bytes([r.randint(0, 255)]) + data[at + 1:]
        elif kind == 3: data = data.replace(b"\r\n", b"\n", r.randint(1, 3))
        elif kind == 4: data = data[:at]
        elif kind == 5: i = data.find(b"\r\n"); data = data[:i + 2] + r.choice(JUNK) + data[i + 2:]
        else: data = data.replace(b"\r\n", b"\r", 1) if r.random() < 0.5 else data.replace(b" ", b"  ", 1)
    return data
for i in range(count):
    data = request()
    if r.random() < 0.3: data += request()
    kind = "valid"
    if r.random() < 0.66: data = damage(data); kind = "broken"
    print(f"{seed}-{i}-{kind}\t{data.hex()}")
