# Writes cases.in (label TAB hex) for probe.sw's read mode, and serve.in for its serve mode.
H = b"Host: a\r\n"
def req(line=b"GET / HTTP/1.1", headers=b"", body=b"", host=True):
    return line + b"\r\n" + (H if host else b"") + headers + b"\r\n" + body
def post(headers, body=b""):
    return req(b"POST / HTTP/1.1", headers, body)
CH = b"Transfer-Encoding: chunked\r\n"
cases = []
def add(label, data): cases.append((label, data))

# 1. smuggling
add("clte", post(b"Content-Length: 4\r\n" + CH, b"0\r\n\r\nGET /x HTTP/1.1\r\nHost: a\r\n\r\n"))
add("tecl", post(CH + b"Content-Length: 4\r\n", b"0\r\n\r\n"))
for label, te in [
    ("te-plain", b"Transfer-Encoding: chunked"), ("te-upper", b"TRANSFER-ENCODING: CHUNKED"),
    ("te-nospace", b"Transfer-Encoding:chunked"), ("te-tab", b"Transfer-Encoding:\tchunked"),
    ("te-trailing-blank", b"Transfer-Encoding: chunked \t"), ("te-xchunked", b"Transfer-Encoding: xchunked"),
    ("te-space-colon", b"Transfer-Encoding : chunked"), ("te-tab-colon", b"Transfer-Encoding\t: chunked"),
    ("te-vt", b"Transfer-Encoding: \x0bchunked"), ("te-ff-after", b"Transfer-Encoding: chunked\x0c"),
    ("te-nul", b"Transfer-Encoding: chunked\x00"), ("te-cr-inside", b"Transfer-Encoding: chunked\r"),
    ("te-lead-blank-line", b" Transfer-Encoding: chunked"), ("te-fold", b"X: y\r\n Transfer-Encoding: chunked"),
    ("te-fold-value", b"Transfer-Encoding:\r\n chunked"), ("te-name-nl", b"Transfer-Encoding\r\n: chunked"),
    ("te-list-identity", b"Transfer-Encoding: chunked, identity"), ("te-identity-first", b"Transfer-Encoding: identity, chunked"),
    ("te-gzip-chunked", b"Transfer-Encoding: gzip, chunked"), ("te-comma", b"Transfer-Encoding: chunked,"),
    ("te-comma-first", b"Transfer-Encoding: ,chunked"),
    ("te-kelvin", "Transfer-Encoding: chun\u212aed".encode()), ("te-nbsp", "Transfer-Encoding: chunked\u00a0".encode()),
    ("te-quoted", b'Transfer-Encoding: "chunked"'), ("te-param", b"Transfer-Encoding: chunked;q=1"),
    ("te-two-lines", b"Transfer-Encoding: chunked\r\nTransfer-Encoding: chunked"),
    ("te-two-differ", b"Transfer-Encoding: chunked\r\nTransfer-encoding: x"),
    ("te-underscore", b"Transfer_Encoding: chunked"), ("te-latin1", b"Transfer-Encoding: chunked\xa0"),
    ("te-empty", b"Transfer-Encoding:"),
]:
    add(label, post(te + b"\r\n", b"3\r\nabc\r\n0\r\n\r\n"))
add("te-http10", req(b"POST / HTTP/1.0", CH, b"0\r\n\r\n"))
add("cl0-get-with-body", req(b"GET / HTTP/1.1", b"Content-Length: 5\r\n", b"abcdeGET /x HTTP/1.1\r\nHost: a\r\n\r\n"))
add("no-length-post-then-bytes", post(b"", b"abcde"))
for label, cl in [
    ("cl-plain", b"Content-Length: 3"), ("cl-nospace", b"Content-Length:3"), ("cl-blanks", b"Content-Length: \t 3 \t"),
    ("cl-leading-zero", b"Content-Length: 03"), ("cl-19-digits", b"Content-Length: 0000000000000000003"),
    ("cl-20-digits", b"Content-Length: 00000000000000000003"), ("cl-plus", b"Content-Length: +3"),
    ("cl-minus", b"Content-Length: -3"), ("cl-list-same", b"Content-Length: 3, 3"), ("cl-list-nospace", b"Content-Length: 3,3"),
    ("cl-list-differ", b"Content-Length: 3, 4"), ("cl-two-same", b"Content-Length: 3\r\nContent-Length: 3"),
    ("cl-two-same-case", b"Content-Length: 3\r\ncontent-length: 3 "), ("cl-two-differ", b"Content-Length: 3\r\nContent-Length: 4"),
    ("cl-two-03", b"Content-Length: 3\r\nContent-Length: 03"), ("cl-hex", b"Content-Length: 0x3"),
    ("cl-decimal-point", b"Content-Length: 3.0"), ("cl-exp", b"Content-Length: 3e0"), ("cl-inner-space", b"Content-Length: 3 3"),
    ("cl-vt", b"Content-Length: \x0b3"), ("cl-arabic-digit", "Content-Length: \u0663".encode()),
    ("cl-fullwidth-digit", "Content-Length: \uff13".encode()), ("cl-empty", b"Content-Length:"),
    ("cl-space-colon", b"Content-Length : 3"), ("cl-underscore", b"Content_Length: 3"),
    ("cl-huge", b"Content-Length: 99999999999999999999999"), ("cl-over-limit", b"Content-Length: 1048577"),
    ("cl-fold", b"Content-Length:\r\n 3"), ("cl-semicolon", b"Content-Length: 3;"), ("cl-quoted", b'Content-Length: "3"'),
]:
    add(label, post(cl + b"\r\n", b"abcd"))
for label, body in [
    ("chunk-plain", b"3\r\nabc\r\n0\r\n\r\n"), ("chunk-upper-hex", b"A\r\n0123456789\r\n0\r\n\r\n"),
    ("chunk-leading-zeros", b"00000003\r\nabc\r\n00000000\r\n\r\n"), ("chunk-9-digits", b"000000003\r\nabc\r\n0\r\n\r\n"),
    ("chunk-ext", b"3;x=y\r\nabc\r\n0\r\n\r\n"), ("chunk-ext-bare", b"3;\r\nabc\r\n0\r\n\r\n"),
    ("chunk-ext-on-last", b"3\r\nabc\r\n0;x\r\n\r\n"), ("chunk-space", b"3 \r\nabc\r\n0\r\n\r\n"),
    ("chunk-tab", b"3\t\r\nabc\r\n0\r\n\r\n"), ("chunk-lead-space", b" 3\r\nabc\r\n0\r\n\r\n"),
    ("chunk-0x", b"0x3\r\nabc\r\n0\r\n\r\n"), ("chunk-plus", b"+3\r\nabc\r\n0\r\n\r\n"), ("chunk-minus", b"-3\r\nabc\r\n0\r\n\r\n"),
    ("chunk-size-lf", b"3\nabc\r\n0\r\n\r\n"), ("chunk-size-crcr", b"3\r\r\nabc\r\n0\r\n\r\n"),
    ("chunk-size-cr-only", b"3\rabc\r\n0\r\n\r\n"), ("chunk-data-lf", b"3\r\nabc\n0\r\n\r\n"),
    ("chunk-data-no-end", b"3\r\nabc0\r\n\r\n"), ("chunk-data-long", b"3\r\nabcd\r\n0\r\n\r\n"),
    ("chunk-data-short-crlf-inside", b"5\r\nab\r\n0\r\n\r\n"), ("chunk-last-lf", b"3\r\nabc\r\n0\n\n"),
    ("chunk-last-crlf-lf", b"3\r\nabc\r\n0\r\n\n"), ("chunk-trailer", b"3\r\nabc\r\n0\r\nX: y\r\n\r\n"),
    ("chunk-trailer-cl", b"3\r\nabc\r\n0\r\nContent-Length: 9\r\n\r\n"), ("chunk-overflow-16", b"10000000000000003\r\nabc\r\n0\r\n\r\n"),
    ("chunk-ffffffff", b"ffffffff\r\nabc"), ("chunk-empty-size", b"\r\nabc\r\n0\r\n\r\n"), ("chunk-only-last", b"0\r\n\r\n"),
    ("chunk-last-00", b"3\r\nabc\r\n00\r\n\r\n"), ("chunk-nul", b"3\x00\r\nabc\r\n0\r\n\r\n"),
    ("chunk-then-next", b"3\r\nabc\r\n0\r\n\r\nGET /x HTTP/1.1\r\nHost: a\r\n\r\n"),
    ("chunk-fullwidth", "\uff13\r\nabc\r\n0\r\n\r\n".encode()),
]:
    add(label, post(CH, body))
# line ends, folding, blanks
for label, data in [
    ("lf-request-line", b"GET / HTTP/1.1\nHost: a\r\n\r\n"), ("lf-everywhere", b"GET / HTTP/1.1\nHost: a\n\n"),
    ("lf-header", b"GET / HTTP/1.1\r\nHost: a\nX: b\r\n\r\n"), ("lf-final", b"GET / HTTP/1.1\r\nHost: a\r\n\n"),
    ("lf-final-then-request", b"GET / HTTP/1.1\r\nHost: a\r\n\nGET /x HTTP/1.1\r\nHost: b\r\n\r\n"),
    ("cr-in-request-line", b"GET / HTTP/1.1\rX\r\nHost: a\r\n\r\n"), ("cr-in-value", b"GET / HTTP/1.1\r\nHost: a\r\nX: b\rc\r\n\r\n"),
    ("cr-end-value", b"GET / HTTP/1.1\r\nHost: a\r\nX: b\r\r\n\r\n"), ("crcrlf-request-line", b"GET / HTTP/1.1\r\r\nHost: a\r\n\r\n"),
    ("cr-only-lines", b"GET / HTTP/1.1\rHost: a\r\r"), ("fold-space", b"GET / HTTP/1.1\r\nHost: a\r\nX: b\r\n c\r\n\r\n"),
    ("fold-tab", b"GET / HTTP/1.1\r\nHost: a\r\nX: b\r\n\tc\r\n\r\n"), ("fold-first", b"GET / HTTP/1.1\r\n Host: a\r\n\r\n"),
    ("lead-crlf", b"\r\nGET / HTTP/1.1\r\nHost: a\r\n\r\n"), ("lead-crlf-x2", b"\r\n\r\nGET / HTTP/1.1\r\nHost: a\r\n\r\n"),
    ("lead-lf", b"\nGET / HTTP/1.1\r\nHost: a\r\n\r\n"), ("lead-space", b" GET / HTTP/1.1\r\nHost: a\r\n\r\n"),
    ("two-spaces", b"GET  / HTTP/1.1\r\nHost: a\r\n\r\n"), ("tab-separators", b"GET\t/\tHTTP/1.1\r\nHost: a\r\n\r\n"),
    ("trailing-space", b"GET / HTTP/1.1 \r\nHost: a\r\n\r\n"), ("vt-in-line", b"GET /\x0b HTTP/1.1\r\nHost: a\r\n\r\n"),
    ("space-in-target", b"GET /a b HTTP/1.1\r\nHost: a\r\n\r\n"), ("four-parts", b"GET / HTTP/1.1 HTTP/1.1\r\nHost: a\r\n\r\n"),
    ("http09", b"GET /\r\nHost: a\r\n\r\n"), ("version-12", b"GET / HTTP/1.2\r\nHost: a\r\n\r\n"),
    ("version-2", b"GET / HTTP/2.0\r\nHost: a\r\n\r\n"), ("version-pad", b"GET / HTTP/01.1\r\nHost: a\r\n\r\n"),
    ("version-110", b"GET / HTTP/1.10\r\nHost: a\r\n\r\n"), ("version-lower", b"GET / http/1.1\r\nHost: a\r\n\r\n"),
    ("method-lower", b"get / HTTP/1.1\r\nHost: a\r\n\r\n"), ("method-odd", b"G!#$%&'*+-.^_`|~ / HTTP/1.1\r\nHost: a\r\n\r\n"),
    ("method-colon", b"GE:T / HTTP/1.1\r\nHost: a\r\n\r\n"), ("method-connect", b"CONNECT /x HTTP/1.1\r\nHost: a\r\n\r\n"),
    ("method-connect-authority", b"CONNECT a:443 HTTP/1.1\r\nHost: a\r\n\r\n"), ("options-star", b"OPTIONS * HTTP/1.1\r\nHost: a\r\n\r\n"),
    ("method-head-lower", b"head / HTTP/1.1\r\nHost: a\r\n\r\n"),
    ("name-nul", b"GET / HTTP/1.1\r\nHost: a\r\nX\x00: b\r\n\r\n"), ("value-nul", b"GET / HTTP/1.1\r\nHost: a\r\nX: b\x00c\r\n\r\n"),
    ("name-empty", b"GET / HTTP/1.1\r\nHost: a\r\n: b\r\n\r\n"), ("no-colon", b"GET / HTTP/1.1\r\nHost: a\r\nXb\r\n\r\n"),
    ("name-paren", b"GET / HTTP/1.1\r\nHost: a\r\nX(: b\r\n\r\n"), ("name-utf8", "GET / HTTP/1.1\r\nHost: a\r\nX\u00e9: b\r\n\r\n".encode()),
    ("value-latin1", b"GET / HTTP/1.1\r\nHost: a\r\nX: caf\xe9\r\n\r\n"), ("value-utf8", "GET / HTTP/1.1\r\nHost: a\r\nX: caf\u00e9\u0085\u2028\r\n\r\n".encode()),
    ("value-tab-inside", b"GET / HTTP/1.1\r\nHost: a\r\nX: b\tc\r\n\r\n"), ("value-del", b"GET / HTTP/1.1\r\nHost: a\r\nX: b\x7fc\r\n\r\n"),
    ("value-empty", b"GET / HTTP/1.1\r\nHost: a\r\nX:\r\n\r\n"),
    ("repeat-header", b"GET / HTTP/1.1\r\nHost: a\r\nAuthorization: one\r\nauthorization: two\r\nX-Forwarded-For: evil\r\nX-Forwarded-For: real\r\n\r\n"),
    ("no-host", b"GET / HTTP/1.1\r\n\r\n"), ("no-host-10", b"GET / HTTP/1.0\r\n\r\n"), ("two-hosts-same", b"GET / HTTP/1.1\r\nHost: a\r\nHost: a\r\n\r\n"),
    ("host-empty", b"GET / HTTP/1.1\r\nHost:\r\n\r\n"), ("host-list", b"GET / HTTP/1.1\r\nHost: a, b\r\n\r\n"),
    ("host-odd", b"GET / HTTP/1.1\r\nHost: a/../b @c\r\n\r\n"),
    ("connection-close", b"GET / HTTP/1.1\r\nHost: a\r\nConnection: close\r\n\r\n"),
    ("connection-names-cl", b"POST / HTTP/1.1\r\nHost: a\r\nConnection: Content-Length\r\nContent-Length: 3\r\n\r\nabc"),
    ("connection-10-keepalive", b"GET / HTTP/1.0\r\nHost: a\r\nConnection: keep-alive\r\n\r\n"),
    ("expect", b"POST / HTTP/1.1\r\nHost: a\r\nExpect: 100-continue\r\nContent-Length: 3\r\n\r\nabc"),
    ("upgrade-h2c", b"GET / HTTP/1.1\r\nHost: a\r\nConnection: Upgrade, HTTP2-Settings\r\nUpgrade: h2c\r\nHTTP2-Settings: AAMAAABkAAQAAP__\r\n\r\n"),
    ("h2-preface", b"PRI * HTTP/2.0\r\n\r\nSM\r\n\r\n"),
]:
    add(label, data)
# targets
for label, target in [
    ("abs-other-host", b"http://evil.example/admin"), ("abs-query-in-authority", b"http://a?/admin"),
    ("abs-query-in-authority-2", b"http://a?x=1/admin/delete"), ("abs-userinfo", b"http://u:p@a:80/x"),
    ("abs-case", b"HtTpS://A/x"), ("abs-no-path", b"http://a"), ("abs-no-path-query", b"http://a?x=1"),
    ("abs-empty-authority", b"http:///admin"), ("abs-ftp", b"ftp://a/x"), ("abs-one-slash", b"http:/a/x"),
    ("abs-backslash", b"http://a\\b/c"), ("abs-nested", b"http://a/http://b/c"), ("abs-at-path", b"http://a@b/c"),
    ("authority", b"a:443"), ("star", b"*"), ("no-slash", b"admin"), ("query-only", b"?x=1"),
    ("enc-slash", b"/a%2Fb/c"), ("enc-slash-lower", b"/a%2fb"), ("double-enc", b"/a%252Fb"), ("triple-enc", b"/a%25252Fb"),
    ("dots", b"/a/../b/./c"), ("dots-enc", b"/a/%2e%2e/b/%2E"), ("dots-enc-slash", b"/public/..%2Fadmin"),
    ("dots-leading", b"/../../etc/passwd"), ("dots-semi", b"/public/..;/admin"),
    ("empty-lead", b"//admin"), ("empty-many", b"///admin///x//"), ("trailing-slash", b"/admin/"),
    ("enc-letter", b"/%61dmin"), ("enc-letter-upper-hex", b"/%41DMIN"), ("case", b"/ADMIN"), ("matrix", b"/admin;x=1"),
    ("enc-question", b"/admin%3Fx=1"), ("enc-hash", b"/admin%23x"), ("hash", b"/admin#x"), ("backslash", b"/a\\b\\..\\c"),
    ("enc-backslash", b"/a%5C..%5Cb"), ("nul", b"/admin%00"), ("nul-mid", b"/ad%00min"), ("lf", b"/a%0Ab"), ("cr", b"/a%0Db"),
    ("tab", b"/a%09b"), ("del", b"/a%7Fb"), ("enc-space", b"/a%20b"), ("space-end", b"/admin%20"), ("c1-control", b"/a%C2%85b"),
    ("raw-ff", b"/a\xffb"), ("raw-utf8", "/caf\u00e9".encode()), ("enc-utf8", b"/caf%C3%A9"), ("enc-latin1", b"/caf%E9"),
    ("overlong-slash-2", b"/a%C0%AFb"), ("overlong-slash-3", b"/a%E0%80%AFb"), ("overlong-dot", b"/%C0%AE%C0%AE/x"),
    ("overlong-nul", b"/a%C0%80"), ("surrogate", b"/a%ED%A0%80"), ("above-max", b"/a%F4%90%80%80"), ("cut-short", b"/a%E2%82"),
    ("fullwidth-slash", b"/a%EF%BC%8Fb"), ("rtl-override", b"/a%E2%80%AEb"), ("bom", b"/%EF%BB%BFadmin"),
    ("bad-escape-1", b"/a%"), ("bad-escape-2", b"/a%4"), ("bad-escape-g", b"/a%4G"), ("bad-escape-u", b"/a%u0041"),
    ("plus", b"/a+b?x=a+b"), ("query-empty", b"/a?"), ("query-two-marks", b"/a?b?c=d"), ("query-repeat", b"/a?x=1&x=2&X=3"),
    ("query-odd", b"/a?x=%26&=v&&k&k2=&a=b=c"), ("query-semicolon", b"/a?x=1;y=2"), ("query-enc-name", b"/a?%78=1&x=2"),
    ("query-nul", b"/a?x=%00"), ("query-slashes", b"/a?/b//c/../d"), ("query-bad-utf8", b"/a?x=%FF"),
]:
    add("t-" + label, req(b"GET " + target + b" HTTP/1.1"))
with open("cases.in", "w") as out:
    for label, data in cases: out.write(f"{label}\t{data.hex()}\n")

good = b"GET /ok HTTP/1.1\r\nHost: a\r\n\r\n"
serve = [
    ("good-good", good + good),
    ("bad-then-good", b"GET / HTTP/1.1\r\nHost : a\r\n\r\n" + good),
    ("good-bad-good", good + b"GET / HTTP/1.1\r\n\r\n" + good),
    ("clte-then-good", post(b"Content-Length: 4\r\n" + CH, b"0\r\n\r\n") + good),
    ("close-then-good", b"GET /c HTTP/1.1\r\nHost: a\r\nConnection: close\r\n\r\n" + good),
    ("http10-then-good", b"GET /c HTTP/1.0\r\nHost: a\r\n\r\n" + good),
    ("head-then-good", b"HEAD /h HTTP/1.1\r\nHost: a\r\n\r\n" + good),
    ("head-lower", b"head /h HTTP/1.1\r\nHost: a\r\n\r\n"),
    ("post-nolength-body-is-next", post(b"", b"GET /smuggled HTTP/1.1\r\nHost: a\r\n\r\n")),
    ("get-cl-body-not-next", req(b"GET /g HTTP/1.1", b"Content-Length: 35\r\n", b"GET /smuggled HTTP/1.1\r\nHost: a\r\n\r\n") + good),
    ("refused-head", b"HEAD / HTTP/1.1\r\n\r\n"),
    ("crlf-between", post(b"Content-Length: 3\r\n", b"abc") + b"\r\n" + good),
    ("crlf-x2-between", post(b"Content-Length: 3\r\n", b"abc") + b"\r\n\r\n" + good),
    ("partial-tail", good + b"GET /part"),
] + [("spelling " + t.decode(), b"GET " + t + b" HTTP/1.1\r\nHost: public.example\r\n\r\n") for t in [
    b"/admin", b"//admin", b"/admin/", b"///admin//", b"/%61dmin", b"/%61%64%6D%69%6E", b"http://other.example/admin",
    b"http://public.example?/admin", b"/./admin", b"/x/../admin", b"/admin;a=b", b"/ADMIN", b"/admin%2F", b"/admin%20"]]
with open("serve.in", "w") as out:
    for label, data in serve: out.write(f"{label}\t{data.hex()}\n")
print(len(cases), len(serve))
