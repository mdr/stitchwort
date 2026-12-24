import sys, os, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from lib import exchange, honest
port = int(open(sys.argv[1]).read()); out = sys.argv[2]
ok = b'{"postcode":"EH1 1AA","grams":1000}'
def post(body, extra=b"", cl=None):
    return b"POST /quotes HTTP/1.1\r\nHost: x\r\n" + extra + (b"Content-Length: %d\r\n" % (len(body) if cl is None else cl)) + b"\r\n" + body
def chunked(parts, extra=b""):
    return b"POST /quotes HTTP/1.1\r\nHost: x\r\nTransfer-Encoding: chunked\r\n" + extra + b"\r\n" + parts
C = {}
C["00-valid-post"] = post(ok)
C["01-two-lengths-differ"] = b"POST /quotes HTTP/1.1\r\nHost: x\r\nContent-Length: 35\r\nContent-Length: 5\r\n\r\n" + ok
C["02-two-lengths-same"] = b"POST /quotes HTTP/1.1\r\nHost: x\r\nContent-Length: 35\r\nContent-Length: 35\r\n\r\n" + ok
C["03-length-list-same"] = b"POST /quotes HTTP/1.1\r\nHost: x\r\nContent-Length: 35, 35\r\n\r\n" + ok
C["04-length-and-chunked"] = b"POST /quotes HTTP/1.1\r\nHost: x\r\nContent-Length: 4\r\nTransfer-Encoding: chunked\r\n\r\n23\r\n" + ok + b"\r\n0\r\n\r\n"
C["05-chunked-plain"] = chunked(b"23\r\n" + ok + b"\r\n0\r\n\r\n")
C["06-chunked-odd-size-hex-prefix"] = chunked(b"0x23\r\n" + ok + b"\r\n0\r\n\r\n")
C["07-chunked-size-plus"] = chunked(b"+23\r\n" + ok + b"\r\n0\r\n\r\n")
C["08-chunked-size-huge"] = chunked(b"FFFFFFFFFFFFFFFFFFFFFFFF\r\n" + ok + b"\r\n0\r\n\r\n")
C["09-chunked-size-space"] = chunked(b"23 \r\n" + ok + b"\r\n0\r\n\r\n")
C["10-chunked-bare-lf"] = chunked(b"23\n" + ok + b"\n0\n\n")
C["11-chunked-ext"] = chunked(b"23;a=b\r\n" + ok + b"\r\n0\r\n\r\n")
C["12-te-chunked-twice"] = b"POST /quotes HTTP/1.1\r\nHost: x\r\nTransfer-Encoding: chunked, chunked\r\n\r\n23\r\n" + ok + b"\r\n0\r\n\r\n"
C["13-te-gzip-chunked"] = b"POST /quotes HTTP/1.1\r\nHost: x\r\nTransfer-Encoding: gzip, chunked\r\n\r\n23\r\n" + ok + b"\r\n0\r\n\r\n"
C["14-te-identity"] = b"POST /quotes HTTP/1.1\r\nHost: x\r\nTransfer-Encoding: identity\r\nContent-Length: 35\r\n\r\n" + ok
C["15-te-xchunked"] = b"POST /quotes HTTP/1.1\r\nHost: x\r\nTransfer-Encoding: xchunked\r\nContent-Length: 35\r\n\r\n" + ok
C["16-te-chunked-http10"] = b"POST /quotes HTTP/1.0\r\nHost: x\r\nTransfer-Encoding: chunked\r\n\r\n23\r\n" + ok + b"\r\n0\r\n\r\n"
C["17-te-tab-chunked"] = b"POST /quotes HTTP/1.1\r\nHost: x\r\nTransfer-Encoding:\tchunked\r\nContent-Length: 4\r\n\r\n23\r\n" + ok + b"\r\n0\r\n\r\n"
C["18-te-case-ChUnKeD"] = b"POST /quotes HTTP/1.1\r\nHost: x\r\nTransfer-Encoding: ChUnKeD\r\n\r\n23\r\n" + ok + b"\r\n0\r\n\r\n"
C["20-bare-lf-lines"] = b"GET /zones/2 HTTP/1.1\nHost: x\n\n"
C["21-bare-cr-in-value"] = b"GET /zones/2 HTTP/1.1\r\nHost: x\r\nX: a\rb\r\n\r\n"
C["22-space-before-colon"] = b"POST /quotes HTTP/1.1\r\nHost: x\r\nContent-Length : 35\r\n\r\n" + ok
C["23-folded-header"] = b"GET /zones/2 HTTP/1.1\r\nHost: x\r\nX-A: one\r\n two\r\n\r\n"
C["24-space-before-first-header"] = b"GET /zones/2 HTTP/1.1\r\n Host: x\r\nHost: y\r\n\r\n"
C["25-no-host"] = b"GET /zones/2 HTTP/1.1\r\n\r\n"
C["26-two-hosts"] = b"GET /zones/2 HTTP/1.1\r\nHost: a\r\nHost: b\r\n\r\n"
C["27-http10-no-host"] = b"GET /zones/2 HTTP/1.0\r\n\r\n"
C["28-http09"] = b"GET /zones/2\r\n"
C["29-http2-version"] = b"GET /zones/2 HTTP/2.0\r\nHost: x\r\n\r\n"
C["30-version-lowercase"] = b"GET /zones/2 http/1.1\r\nHost: x\r\n\r\n"
C["31-two-spaces-request-line"] = b"GET  /zones/2 HTTP/1.1\r\nHost: x\r\n\r\n"
C["32-tab-request-line"] = b"GET\t/zones/2\tHTTP/1.1\r\nHost: x\r\n\r\n"
C["33-leading-crlf"] = b"\r\n\r\nGET /zones/2 HTTP/1.1\r\nHost: x\r\n\r\n"
C["34-absolute-form"] = b"GET http://evil.example/zones/2 HTTP/1.1\r\nHost: x\r\n\r\n"
C["35-asterisk-form"] = b"OPTIONS * HTTP/1.1\r\nHost: x\r\n\r\n"
C["36-connect"] = b"CONNECT x:80 HTTP/1.1\r\nHost: x\r\n\r\n"
C["37-method-lower"] = b"get /zones/2 HTTP/1.1\r\nHost: x\r\n\r\n"
C["38-method-long"] = b"G" * 5000 + b" /zones/2 HTTP/1.1\r\nHost: x\r\n\r\n"
C["39-head"] = b"HEAD /zones/2 HTTP/1.1\r\nHost: x\r\n\r\n"
C["40-target-100k"] = b"GET /" + b"a" * 100000 + b" HTTP/1.1\r\nHost: x\r\n\r\n"
C["41-header-value-100k"] = b"GET /zones/2 HTTP/1.1\r\nHost: x\r\nX: " + b"a" * 100000 + b"\r\n\r\n"
C["42-headers-5000"] = b"GET /zones/2 HTTP/1.1\r\nHost: x\r\n" + b"".join(b"X-%d: y\r\n" % i for i in range(5000)) + b"\r\n"
C["43-head-endless-2MB"] = b"GET /zones/2 HTTP/1.1\r\nHost: x\r\nX: " + b"a" * 2000000
C["44-no-line-end-2MB"] = b"A" * 2000000
C["45-nul-in-target"] = b"GET /zones/2\x00 HTTP/1.1\r\nHost: x\r\n\r\n"
C["46-nul-in-header-value"] = b"GET /zones/2 HTTP/1.1\r\nHost: x\r\nX: a\x00b\r\n\r\n"
C["47-nul-in-header-name"] = b"GET /zones/2 HTTP/1.1\r\nHost: x\r\nX\x00Y: a\r\n\r\n"
C["48-pct-nul-target"] = b"GET /zones/2%00 HTTP/1.1\r\nHost: x\r\n\r\n"
C["49-bad-utf8-target-raw"] = b"GET /zones/\xff\xfe HTTP/1.1\r\nHost: x\r\n\r\n"
C["50-bad-utf8-target-pct"] = b"GET /zones/%ff%fe HTTP/1.1\r\nHost: x\r\n\r\n"
C["51-pct-truncated"] = b"GET /zones/%2 HTTP/1.1\r\nHost: x\r\n\r\n"
C["52-dotdot"] = b"GET /zones/../../etc/passwd HTTP/1.1\r\nHost: x\r\n\r\n"
C["53-pct-slash"] = b"GET /zones%2f2 HTTP/1.1\r\nHost: x\r\n\r\n"
C["54-zone-huge-number"] = b"GET /zones/" + b"9" * 5000 + b" HTTP/1.1\r\nHost: x\r\n\r\n"
C["55-query-and-fragment"] = b"GET /zones/2?a=b#c HTTP/1.1\r\nHost: x\r\n\r\n"
C["56-utf8-header-value"] = "GET /zones/2 HTTP/1.1\r\nHost: x\r\nX: caf\u00e9\r\n\r\n".encode()
C["57-header-no-colon"] = b"GET /zones/2 HTTP/1.1\r\nHost: x\r\nNoColonHere\r\n\r\n"
C["58-empty-header-name"] = b"GET /zones/2 HTTP/1.1\r\nHost: x\r\n: v\r\n\r\n"
C["60-length-negative"] = post(ok, cl=-1)
C["61-length-plus"] = b"POST /quotes HTTP/1.1\r\nHost: x\r\nContent-Length: +35\r\n\r\n" + ok
C["62-length-hex"] = b"POST /quotes HTTP/1.1\r\nHost: x\r\nContent-Length: 0x23\r\n\r\n" + ok
C["63-length-huge"] = b"POST /quotes HTTP/1.1\r\nHost: x\r\nContent-Length: 99999999999999999999999999\r\n\r\n" + ok
C["64-length-10MB-claimed"] = b"POST /quotes HTTP/1.1\r\nHost: x\r\nContent-Length: 10000000\r\n\r\n" + ok
C["65-length-short-pipelined-rest"] = post(ok + b"GET /zones/2 HTTP/1.1\r\nHost: x\r\n\r\n", cl=35)
C["66-length-space-inside"] = b"POST /quotes HTTP/1.1\r\nHost: x\r\nContent-Length: 3 5\r\n\r\n" + ok
C["67-post-no-length"] = b"POST /quotes HTTP/1.1\r\nHost: x\r\n\r\n" + ok
C["68-get-with-body"] = b"GET /zones/2 HTTP/1.1\r\nHost: x\r\nContent-Length: 35\r\n\r\n" + ok
C["69-expect-continue"] = b"POST /quotes HTTP/1.1\r\nHost: x\r\nExpect: 100-continue\r\nContent-Length: 35\r\n\r\n"
C["70-body-bad-utf8"] = post(b'{"postcode":"EH\xff\xfe","grams":1000}')
C["71-body-nul"] = post(b'{"postcode":"EH\x00","grams":1000}')
C["72-body-escaped-nul"] = post(b'{"postcode":"EH\\u0000","grams":1000}')
C["73-json-deep-100k"] = post(b"[" * 100000)
C["74-json-deep-obj-100k"] = post(b'{"a":' * 100000)
C["75-json-wide-50k-keys"] = post(b"{" + b",".join(b'"k%d":1' % i for i in range(50000)) + b',"postcode":"EH1","grams":1}')
C["76-json-repeated-key"] = post(b'{"postcode":"ROCKALL","postcode":"EH1 1AA","grams":1000}')
C["77-json-repeated-key-rev"] = post(b'{"postcode":"EH1 1AA","postcode":"ROCKALL","grams":1000}')
C["78-json-number-5000-digits"] = post(b'{"postcode":"EH1","grams":' + b"9" * 5000 + b"}")
C["79-json-number-exp"] = post(b'{"postcode":"EH1","grams":1e400}')
C["80-json-number-1e3"] = post(b'{"postcode":"EH1","grams":1e3}')
C["81-json-number-float"] = post(b'{"postcode":"EH1","grams":1000.0}')
C["82-json-number-neg0"] = post(b'{"postcode":"EH1","grams":-0}')
C["83-json-number-leading-zero"] = post(b'{"postcode":"EH1","grams":01000}')
C["84-json-lone-surrogate"] = post(b'{"postcode":"EH\\ud800","grams":1000}')
C["85-json-surrogate-pair"] = post(b'{"postcode":"EH\\ud83d\\ude00","grams":1000}')
C["86-json-trailing-garbage"] = post(ok + b"xyz")
C["87-json-bom"] = post(b"\xef\xbb\xbf" + ok)
C["88-json-extra-field"] = post(b'{"postcode":"EH1 1AA","grams":1000,"admin":true}')
C["89-json-string-1MB"] = post(b'{"postcode":"EH' + b"A" * 1000000 + b'","grams":1000}')
C["90-json-escape-in-key"] = post(b'{"post\\u0063ode":"EH1 1AA","grams":1000}')
C["91-json-grams-string"] = post(b'{"postcode":"EH1 1AA","grams":"1000"}')
C["92-json-grams-2pow53"] = post(b'{"postcode":"EH1 1AA","grams":9007199254740993}')
C["93-content-type-xml"] = post(ok, extra=b"Content-Type: text/xml\r\n")
C["94-terminal-escapes-target"] = b"GET /zones/\x1b[2J\x1b[31mPWNED\x07 HTTP/1.1\r\nHost: x\r\n\r\n"
C["95-terminal-escapes-pct"] = b"GET /zones/%1b%5b2J%1b%5b31mPWNED%07%0d%0aFAKE%20LOG%20LINE HTTP/1.1\r\nHost: x\r\n\r\n"
C["96-crlf-in-json-reflected"] = post(b'{"postcode":"EH1 1AA","gr\\r\\nams\\u001b[31m":1000}')
rows = []
for name in sorted(C):
    data = C[name]
    open(os.path.join(out, name + ".bin"), "wb").write(data)
    status, closed, raw, secs, hung = exchange(port, data)
    good, lat = honest(port)
    head = raw.split(b"\r\n\r\n", 1)
    body = head[1][:160].decode("latin1") if len(head) > 1 else raw[:80].decode("latin1")
    rows.append(dict(case=name, sent=len(data), status=status, closed=closed, i_hung_up=hung, secs=round(secs, 2), next_ok=good, next_secs=round(lat, 3), body=body))
    print(name, status, "closed" if closed else "OPEN", "hungup" if hung else "", round(secs, 2), "next", good, round(lat, 3), "|", body[:110].replace("\n", " "), flush=True)
json.dump(rows, open(os.path.join(out, "results.json"), "w"), indent=1)
