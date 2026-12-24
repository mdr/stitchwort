"""Joins rerun.sw's `main`, which can only listen, to a Postgres server, and plays the
other connection (SW-7966; relay.py of the session probe, with a rival added).

  python3 rival.py PROGRAM_PORT POSTGRES_PORT TRANSCRIPT

A comment in a statement's text tells it what to do before that write is passed on:

  /* rival now: NAME xN */        run rival NAME on a connection of its own, the first N times
  /* rival at commit: NAME xN */  run it just before the next COMMIT is passed on, N times
  /* relay: lose commit passed */     pass the next COMMIT on and hang up without its answer
  /* relay: lose commit swallowed */  hang up without passing it on
  /* scenario: NAME */            forget the counts

Each rival is one statement, so one transaction, at Serializable. TRANSCRIPT gets a line
for each write of the program's (`>`, its statements) and each answer (`<`). Loopback only.
"""
import re, select, socket, struct, sys, time
from pgwire import Conn

program, postgres, path = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
log = open(path, "w")

RIVALS = {
    "book": "insert into bookings (event, who) select 1, 'rival' where (select count(*) from bookings where event = 1) < (select seats from events where id = 1)",
}
fired, armed, lose = {}, [], []


def rival(name):
    other = Conn("rival", postgres)
    other.q("set default_transaction_isolation = 'serializable'")
    _, tag, code, text, _ = other.q(RIVALS[name])
    log.write(f"    (the rival, {name}: {code or tag})\n")
    other.close()


def statements(data):
    """The SQL of each Parse message in the program's bytes."""
    found, at = [], 0
    while at + 5 <= len(data):
        size = struct.unpack("!I", data[at + 1 : at + 5])[0]
        if data[at : at + 1] == b"P":
            found.append(data[at + 5 : at + 1 + size].split(b"\0")[1].decode())
        at += 1 + size
    return found


def answers(data):
    """Tags, error codes and ReadyForQuery's status in the server's bytes."""
    found, at = [], 0
    while at + 5 <= len(data):
        size = struct.unpack("!I", data[at + 1 : at + 5])[0]
        kind, body = data[at : at + 1], data[at + 5 : at + 1 + size]
        if kind == b"C":
            found.append(body[:-1].decode())
        elif kind == b"D":
            found.append("row")
        elif kind == b"E":
            found.append("ERROR " + dict((p[:1], p[1:].decode()) for p in body.split(b"\0") if p)[b"C"])
        elif kind == b"Z":
            found.append("ready:" + body.decode())
        at += 1 + size
    return found


def one(caller):
    first = caller.recv(65536)
    if not first:
        return
    server = socket.create_connection(("127.0.0.1", postgres))
    server.setsockopt(socket.IPPROTO_TCP, socket.TCP_NODELAY, 1)
    log.write("connected\n")
    server.sendall(first)
    started = False
    while True:
        ready, _, _ = select.select([caller, server], [], [], 60)
        if not ready:
            return
        for end in ready:
            try:
                data = end.recv(65536)
            except OSError:
                data = b""
            if not data:
                log.write(("> " if end is caller else "< ") + "closed\n")
                server.close()
                return
            if end is server:
                if started:
                    log.write("  < " + ", ".join(answers(data)) + "\n")
                elif b"Z" in data:
                    started = True
                caller.sendall(data)
                continue
            sqls = statements(data)
            if not sqls:
                server.sendall(data)
                continue
            log.write("> " + " | ".join(sqls) + "\n")
            for sql in sqls:
                if "/* scenario:" in sql:
                    fired.clear(); armed.clear(); lose.clear()
                for when, name, count in re.findall(r"/\* rival (now|at commit): (\w+) x(\d+) \*/", sql):
                    key = (when, name)
                    if fired.get(key, 0) < int(count):
                        fired[key] = fired.get(key, 0) + 1
                        if when == "now":
                            rival(name)
                        else:
                            armed.append(name)
                found = re.search(r"/\* relay: lose commit (\w+) \*/", sql)
                if found:
                    lose.append(found.group(1))
            if "COMMIT" in sqls:
                while armed:
                    rival(armed.pop())
                if lose:
                    how = lose.pop()
                    if how == "passed":
                        server.sendall(data)
                        time.sleep(0.5)
                    log.write(f"    (the relay hangs up; COMMIT was {how})\n")
                    server.close()
                    return
            server.sendall(data)


def dial(port, tries):
    for _ in range(tries):
        try:
            joined = socket.create_connection(("127.0.0.1", port))
            joined.setsockopt(socket.IPPROTO_TCP, socket.TCP_NODELAY, 1)
            return joined
        except OSError:
            time.sleep(0.2)
    return None


while True:
    caller = dial(program, 100)
    if caller is None:
        break
    try:
        one(caller)
    except OSError as error:
        log.write("error " + str(error) + "\n")
    caller.close()
    log.flush()
