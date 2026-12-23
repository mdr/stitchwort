#!/usr/bin/env python3
"""The host for sidecar.sw: runs the program, answers each line it prints.

usage: sidecar.py COMMAND...   (the command that runs sidecar.sw)
       sidecar.py --bench N COMMAND...   (N bookings, timing only)
"""
import sqlite3, subprocess, sys, time

args = sys.argv[1:]
bench = 0
if args[0] == "--bench":
    bench, args = int(args[1]), args[2:]

db = sqlite3.connect(":memory:")
db.execute("create table parcels (id integer primary key, owner, postcode, grams, pence)")

requests = [
    "POST\tparcels\ts3cret\tEH1 1AA\t1200",
    "GET\tparcels/0\ts3cret",
    "POST\tparcels\ts3cret\tEH1 1AA\t5000000",
    "POST\tparcels\ts3cret\tROCKALL\t10",
    "GET\tparcels/7\thunter2",
    "GET\tparcels/0\tnobody",
]
if bench:
    requests = ["POST\tparcels\ts3cret\tEH1 1AA\t1200"] * bench
pending = iter(requests)
calls = 0

def answer(name, a):
    if name == "server.next":
        return next(pending, "")
    if name == "server.reply":
        if not bench:
            print(f"-> {a[0]} {a[1]}", file=sys.stderr)
        return ""
    if name == "clock.now":
        return str(time.time_ns() // 1_000_000)
    if name == "log.line":
        if not bench:
            print(f"   log {a[0]} {a[1]} {a[2]}", file=sys.stderr)
        return ""
    if name == "courier.quote":
        return "no service" if a[0] == "ROCKALL" else f"ok {a[1]}"
    if name == "sql.insert":
        cursor = db.execute("insert into parcels (owner, postcode, grams, pence) values (?, ?, ?, ?)", a)
        return str(cursor.lastrowid - 1)
    if name == "sql.find":
        row = db.execute("select owner, postcode, grams, pence from parcels where id = ?", (int(a[0]) + 1,)).fetchone()
        return "\t".join(map(str, row)) if row else ""
    return ""

child = subprocess.Popen(args, stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True, bufsize=1)
started = time.perf_counter()
for line in child.stdout:
    name, *rest = line.rstrip("\n").split("\t")
    calls += 1
    child.stdin.write(answer(name, rest) + "\n")
    child.stdin.flush()
child.wait(timeout=10)
elapsed = time.perf_counter() - started
if bench:
    print(f"{bench} requests, {calls} host calls, {elapsed:.2f} s: "
          f"{elapsed / bench * 1e6:.0f} us a request, {elapsed / calls * 1e6:.0f} us a call", file=sys.stderr)
