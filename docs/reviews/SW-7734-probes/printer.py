# printer.py gen SEED COUNT > in ; printer.py check in out
# gen: random responses with hostile header names, values and bodies. check: read each written
# response with a reader of our own and report anything but exactly one well-framed response.
import random, sys
NAMES = ["x-a", "location", "set-cookie", "Content-Length", "content-length", "CONTENT-LENGTH", "transfer-encoding",
         "Transfer-Encoding", "connection", "Connection", "content-length ", " content-length", "content-length\t",
         "content\u2010length", "x\r\ny", "x:y", "", "x y", "content-type", "x(y)", "content_length", "te", "trailer",
         "keep-alive", "upgrade", "x\u0000"]
VALUES = ["1", "ok", "a\r\nset-cookie: admin=1", "a\nb", "a\rb", "a\r\n\r\nHTTP/1.1 200 OK\r\ncontent-length: 0\r\n\r\n",
          "caf\u00e9", "a\u0085b", "a\u2028b", "a\tb", " lead", "trail ", "", "a\u0000b", "a\u007fb", "chunked", "0",
          "a\u000bb", "\u00a0", "x" * 300]
BODIES = [b"", b"a", b"HTTP/1.1 200 OK\r\ncontent-length: 0\r\n\r\n", b"\r\n\r\n", bytes(range(256)), b"x" * 1000, b"0\r\n\r\n"]
CODES = [200, 201, 204, 205, 304, 299, 301, 400, 404, 500, 599, 100, 199, 600, 0]
METHODS = ["GET", "HEAD", "POST", "head", "OTHER:HEAD", "CONNECT", "OPTIONS", "x"]
if sys.argv[1] == "gen":
    r = random.Random(int(sys.argv[2]))
    for _ in range(int(sys.argv[3])):
        hs = ",".join(r.choice(NAMES).encode().hex() + "=" + r.choice(VALUES).encode().hex() for _ in range(r.randint(0, 4)))
        print("\t".join([str(r.choice(CODES)), r.choice(METHODS), r.choice("01"), r.choice("01"), hs, r.choice(BODIES).hex()]))
else:
    bad = 0; n = 0; kept = 0; dropped = 0
    for line, out in zip(open(sys.argv[2]), open(sys.argv[3])):
        n += 1
        code, method, close, lie, hs, body = line.rstrip("\n").split("\t")
        data = bytes.fromhex(out.strip()); body = bytes.fromhex(body)
        why = []
        end = data.find(b"\r\n\r\n")
        head, after = data[:end], data[end + 4:]
        lines = head.split(b"\r\n")
        code = int(code); code = code if 200 <= code <= 599 else 200
        if not lines[0].startswith(b"HTTP/1.1 %d " % code): why.append("status line")
        if any(b"\r" in l or b"\n" in l or b"\x00" in l for l in lines): why.append("bare line end or NUL in head")
        fields = [l.split(b": ", 1) for l in lines[1:]]
        if any(len(f) != 2 or not f[0] or b" " in f[0] or b":" in f[0] for f in fields): why.append("header line shape")
        names = [f[0] for f in fields if len(f) == 2]
        cl = [f[1] for f in fields if len(f) == 2 and f[0].lower() == b"content-length"]
        bodiless = code in (204, 304)
        if b"transfer-encoding" in [x.lower() for x in names]: why.append("transfer-encoding written")
        conn = [f[1] for f in fields if len(f) == 2 and f[0].lower() == b"connection"]
        if conn != ([b"close"] if close == "1" else []): why.append("connection")
        if bodiless:
            if cl or after: why.append("204/304 with a length or a body")
        else:
            if cl != [b"%d" % len(body)]: why.append("content-length")
            want = b"" if method == "HEAD" else body
            if after != want: why.append("bytes after the head")
        # every header asked for is either written exactly or left out whole
        for pair in filter(None, hs.split(",")):
            name, value = [bytes.fromhex(x) for x in pair.split("=")]
            if [name.lower(), value] in [[f[0], f[1]] for f in fields if len(f) == 2] and name.lower() not in (b"content-length", b"connection", b"transfer-encoding"): kept += 1
            else: dropped += 1
        if why: bad += 1; print("BAD", line.strip(), out.strip()[:200], why)
    print(f"{n} responses, {bad} bad; headers asked for: {kept} written, {dropped} left out")
