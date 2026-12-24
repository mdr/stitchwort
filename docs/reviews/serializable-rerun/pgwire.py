"""The least of a Postgres client: trust sign-in and the simple query protocol.

A statement can be sent without waiting for its answer (`send`, then `blocked`
or `wait`), which is how one connection is seen to wait for another. Every
answer says where an error arrived: the statement it answers is the one sent.
"""
import select, socket, struct


class Lost(Exception):
    pass


class Conn:
    def __init__(self, name, port, database="desk", user="me"):
        self.name, self.trips = name, 0
        self.sock = socket.create_connection(("127.0.0.1", port))
        self.sock.setsockopt(socket.IPPROTO_TCP, socket.TCP_NODELAY, 1)
        body = struct.pack("!I", 196608)
        for key, value in (("user", user), ("database", database)):
            body += key.encode() + b"\0" + value.encode() + b"\0"
        body += b"\0"
        self.sock.sendall(struct.pack("!I", len(body) + 4) + body)
        self.buffer = b""
        self.wait()

    def message(self):
        while len(self.buffer) < 5 or len(self.buffer) < 1 + struct.unpack("!I", self.buffer[1:5])[0]:
            more = self.sock.recv(65536)
            if not more:
                raise Lost("the connection closed")
            self.buffer += more
        size = struct.unpack("!I", self.buffer[1:5])[0]
        tag, body = self.buffer[:1], self.buffer[5 : 1 + size]
        self.buffer = self.buffer[1 + size :]
        return tag, body

    def send(self, sql):
        self.trips += 1
        body = sql.encode() + b"\0"
        self.sock.sendall(b"Q" + struct.pack("!I", len(body) + 4) + body)

    def blocked(self, seconds=0.4):
        """Whether no answer has come after `seconds`."""
        ready, _, _ = select.select([self.sock], [], [], seconds)
        return not ready and not self.buffer

    def wait(self):
        """Reads to ReadyForQuery: (rows, tag, error code or None, error message, status)."""
        rows, tag, code, text = [], None, None, None
        while True:
            kind, body = self.message()
            if kind == b"D":
                count, at, row = struct.unpack("!H", body[:2])[0], 2, []
                for _ in range(count):
                    size = struct.unpack("!i", body[at : at + 4])[0]
                    at += 4
                    if size < 0:
                        row.append(None)
                    else:
                        row.append(body[at : at + size].decode())
                        at += size
                rows.append(tuple(row))
            elif kind == b"C":
                tag = body[:-1].decode()
            elif kind == b"E":
                fields = dict((part[:1], part[1:].decode()) for part in body.split(b"\0") if part)
                code, text = fields[b"C"], fields[b"M"]
            elif kind == b"Z":
                return rows, tag, code, text, body.decode()

    def q(self, sql):
        self.send(sql)
        return self.wait()

    def close(self):
        try:
            self.sock.sendall(b"X" + struct.pack("!I", 4))
        except OSError:
            pass
        self.sock.close()
