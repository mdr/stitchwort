import socket, time
def exchange(port, data, wait=3.0, chunks=None):
    """Send data; returns (status or None, closed_by_server, raw, seconds)."""
    t = time.time()
    s = socket.create_connection(("127.0.0.1", port), timeout=5)
    try:
        s.sendall(data)
    except OSError:
        pass
    raw = b""; closed = False
    s.settimeout(wait)
    hung_up = False
    while True:
        try:
            c = s.recv(65536)
            if not c: closed = True; break
            raw += c
        except socket.timeout:
            if hung_up: break
            hung_up = True
            try: s.shutdown(socket.SHUT_WR)
            except OSError: pass
        except OSError:
            closed = True; raw += b"<reset>"; break
    s.close()
    status = None
    if raw.startswith(b"HTTP/1."):
        try: status = int(raw[9:12])
        except ValueError: pass
    return status, closed, raw, time.time() - t, hung_up
def honest(port, timeout=60):
    t = time.time()
    try:
        s = socket.create_connection(("127.0.0.1", port), timeout=timeout)
        s.sendall(b"GET /zones/2 HTTP/1.1\r\nHost: x\r\n\r\n")
        raw = b""
        while True:
            c = s.recv(65536)
            if not c: break
            raw += c
        s.close()
        return raw.startswith(b"HTTP/1.1 200"), time.time() - t
    except OSError as e:
        return False, time.time() - t
