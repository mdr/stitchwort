"""Servers on this machine for try.sh: python3 servers.py CERT KEY
Prints four ports: one with a certificate nobody signed, one that accepts and
says nothing, one that sends a TLS record a byte at a time without end, one
that hangs up at once."""
import socket, ssl, sys, threading, time

def listen(handle):
    s = socket.create_server(("127.0.0.1", 0))
    def loop():
        while True:
            c, _ = s.accept()
            threading.Thread(target=run, args=(handle, c), daemon=True).start()
    threading.Thread(target=loop, daemon=True).start()
    return s.getsockname()[1]

def run(handle, c):
    try:
        handle(c)
    except OSError as e:
        print("server saw:", e, file=sys.stderr, flush=True)
    c.close()

context = ssl.SSLContext(ssl.PROTOCOL_TLS_SERVER)
context.load_cert_chain(sys.argv[1], sys.argv[2])

def speaks(c):
    with context.wrap_socket(c, server_side=True) as t:
        t.recv(4096)
        t.sendall(b"HTTP/1.1 200 OK\r\nContent-Length: 2\r\nConnection: close\r\n\r\nok")
        t.unwrap()

def silent(c):
    time.sleep(60)

def trickle(c):
    c.sendall(b"\x16\x03\x03\x40\x00")  # a handshake record of 16 KiB
    while True:
        c.sendall(b"\x02")
        time.sleep(0.05)

print(*(listen(h) for h in (speaks, silent, trickle, lambda c: None)), flush=True)
time.sleep(600)
