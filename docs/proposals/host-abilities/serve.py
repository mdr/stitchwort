#!/usr/bin/env python3
"""sidecar.sw answering real HTTP on localhost, one request at a time: a demo.

usage: serve.py [--port N] [--database FILE] COMMAND...   (the command that runs sidecar.sw)

This process owns the socket, the JSON on the wire, SQLite and the clock; the
routes, auth, validation, errors and status codes are the Stitchwort program's.
"""
import argparse, http.server, json, sqlite3, subprocess, sys, time

options = argparse.ArgumentParser()
options.add_argument("--port", type=int, default=8080)
options.add_argument("--database", default=":memory:")
options.add_argument("command", nargs=argparse.REMAINDER)
options = options.parse_args()

db = sqlite3.connect(options.database)
db.execute("create table if not exists parcels (id integer primary key, owner, postcode, grams, pence)")
child = subprocess.Popen(options.command, stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True, bufsize=1)


def field(value):
    """One field of a line to the program: tabs and line ends would split it."""
    return " ".join(str(value).split())


def perform(name, a):
    if name == "clock.now":
        return str(time.time_ns() // 1_000_000)
    if name == "log.line":
        print(f"log {a[0]} {a[1]} {a[2]}", file=sys.stderr)
        return ""
    if name == "courier.quote":
        return "no service" if a[0] == "ROCKALL" else f"ok {a[1]}"
    if name == "sql.insert":
        cursor = db.execute("insert into parcels (owner, postcode, grams, pence) values (?, ?, ?, ?)", a)
        db.commit()
        return str(cursor.lastrowid - 1)
    if name == "sql.find":
        row = db.execute("select owner, postcode, grams, pence from parcels where id = ?", (int(a[0]) + 1,)).fetchone()
        return "\t".join(map(str, row)) if row else ""
    raise ValueError(f"the program asked for {name}")


def next_call():
    line = child.stdout.readline()
    if not line:
        sys.exit("the program ended")
    name, *arguments = line.rstrip("\n").split("\t")
    return name, arguments


def reply(text):
    child.stdin.write(text + "\n")
    child.stdin.flush()


class Handler(http.server.BaseHTTPRequestHandler):
    def respond(self):
        token = field(self.headers.get("Authorization", "").removeprefix("Bearer "))
        fields = [self.command, field(self.path.strip("/")), token]
        body = self.rfile.read(int(self.headers.get("Content-Length") or 0))
        if body:
            try:
                sent = json.loads(body)
                fields += [field(sent["postcode"]), field(sent["grams"])]
            except (ValueError, KeyError, TypeError):
                fields += ["", ""]
        reply("\t".join(fields))
        while (call := next_call())[0] != "server.reply":
            reply(perform(*call))
        status, answer = call[1]
        reply("")
        assert next_call()[0] == "server.next"
        self.send_response(int(status))
        self.send_header("Content-Type", "application/json")
        self.end_headers()
        self.wfile.write(answer.encode() + b"\n")

    do_GET = do_POST = respond


assert next_call()[0] == "server.next"
server = http.server.HTTPServer(("127.0.0.1", options.port), Handler)
print(f"listening on http://127.0.0.1:{options.port}", file=sys.stderr)
try:
    server.serve_forever()
except KeyboardInterrupt:
    child.kill()
