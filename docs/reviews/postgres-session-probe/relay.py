"""Joins session.sw's `main`, which can only listen, to a Postgres server.

  python3 -I relay.py PROGRAM_PORT POSTGRES_PORT DATA_FOLDER TRANSCRIPT

Each connection the program accepts is joined to a new one to the server. The
server's bytes are passed on in odd pieces, and every message's bytes are
written to TRANSCRIPT, `>` for the program's and `<` for the server's. After
the answer to a statement holding `stop the server (MODE)`, the server is
stopped with `pg_ctl stop -m MODE` and started again. Loopback only.

The server, in a throwaway folder: `initdb -D DATA -A trust -U me -E UTF8
--locale=C`, listen_addresses 127.0.0.1 and an unusual port in its
postgresql.conf, `pg_ctl start`, then a user and a database called `desk`.
"""
import itertools, re, select, socket, subprocess, sys, time

program, postgres, data, path = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3], sys.argv[4]
log = open(path, "w")
sizes = itertools.cycle([1, 2, 3, 5, 7, 11, 13, 1, 4, 64])


def dial(port, tries):
    for _ in range(tries):
        try:
            joined = socket.create_connection(("127.0.0.1", port))
            joined.setsockopt(socket.IPPROTO_TCP, socket.TCP_NODELAY, 1)
            return joined
        except OSError:
            time.sleep(0.2)
    return None


def pass_on(to, data):
    while data:
        size = next(sizes)
        to.sendall(data[:size])
        data = data[size:]
        time.sleep(0.0005)


def one(caller):
    first = caller.recv(65536)
    if not first:
        return
    server = dial(postgres, 50)
    log.write("connected\n")
    log.write("> " + first.hex() + "\n")
    server.sendall(first)
    mode = None
    while True:
        ready, _, _ = select.select([caller, server], [], [], 0.5 if mode else 60)
        if mode and not ready:
            subprocess.run(["pg_ctl", "stop", "-m", mode, "-D", data], stdout=subprocess.DEVNULL)
            subprocess.run(["pg_ctl", "start", "-w", "-D", data, "-l", data + "/server.log"], stdout=subprocess.DEVNULL)
            log.write("stopped " + mode + ", and started again\n")
            mode = None
            continue
        if not ready:
            return
        for end in ready:
            try:
                data_in = end.recv(65536)
            except OSError:
                data_in = b""
            if not data_in:
                log.write((">" if end is caller else "<") + " closed\n")
                server.close()
                return
            if end is caller:
                log.write("> " + data_in.hex() + "\n")
                found = re.search(rb"stop the server \((\w+)\)", data_in)
                mode = found.group(1).decode() if found else None
                try:
                    server.sendall(data_in)
                except OSError:
                    pass
            else:
                log.write("< " + data_in.hex() + "\n")
                pass_on(caller, data_in)


while True:
    caller = dial(program, 300)
    if caller is None:
        break
    try:
        one(caller)
    except OSError as error:
        log.write("error " + str(error) + "\n")
    caller.close()
    log.flush()
