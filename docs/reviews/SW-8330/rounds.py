"""Rounds of bookings and payments at the moment a hold runs out (SW-8330).

  rounds.py ROUNDS LENGTH_MS PAUSE_MS SEED DBPORT PORT PORT...

Each round starts with one seat of two sold and the other held for a short
while (Ada's). About when her hold runs out she pays, and three others book.
Who gets a hold pays for it, at once or about when it runs out; who doesn't
asks again about when the others' holds run out. Every request goes to one of
the copies, chosen at random. Then the database is asked what it held after
each commit (replay.sql). Needs `psql` on the PATH.
"""

import collections
import http.client
import json
import os
import random
import subprocess
import sys
import threading
import time

rounds, length, pause, seed, db = map(int, sys.argv[1:6])
copies = [int(port) for port in sys.argv[6:]]
chance = random.Random(seed)
here = os.path.dirname(os.path.abspath(__file__))
replay = open(os.path.join(here, "replay.sql")).read()
answers = collections.Counter()
lock = threading.Lock()


def sql(text):
    run = subprocess.run(
        ["psql", "-h", "127.0.0.1", "-p", str(db), "-U", "desk", "-X", "-q", "-A", "-t",
         "-v", "ON_ERROR_STOP=1", "-v", f"length={length}", "-d", "desk"],
        input=text, capture_output=True, text=True)
    if run.returncode:
        sys.exit(run.stderr)
    return run.stdout.split()


def post(copy, path):
    connection = http.client.HTTPConnection("127.0.0.1", copy, timeout=30)
    connection.request("POST", path, body=b"")
    response = connection.getresponse()
    body = response.read().decode()
    connection.close()
    code = json.loads(body)["code"] if response.status >= 400 else ""
    with lock:
        answers["pay" if path.endswith("pay") else "book", response.status, code] += 1
    return response.status, body


def at(moment):
    time.sleep(max(0, moment - time.time()))


# How long after a hold's end a payment and a booking are sent, in seconds:
# most payments a little before it, most bookings a little after.
def paying():
    return chance.uniform(-10, 2) / 1000


def booking():
    return chance.uniform(-2, 10) / 1000


def ada(hold, over, plan):
    at(over + plan["pay"])
    post(plan["copies"][0], f"/holds/{hold}/pay")


def customer(over, plan):
    at(over + plan["book"])
    status, body = post(plan["copies"][0], "/holds")
    ends = time.time() + length / 1000
    if status != 201:
        at(ends + plan["again"])
        status, body = post(plan["copies"][1], "/holds")
    elif plan["late"]:
        at(ends + plan["pay"])
    if status == 201:
        post(plan["copies"][2], f"/holds/{body}/pay")


# Every choice is drawn before the round, so a seed gives the same ones.
def plan():
    return {"book": booking(), "again": booking(), "pay": paying(), "late": chance.random() < 0.5,
            "copies": [chance.choice(copies) for _ in range(3)]}


most = collections.Counter()
over_sold = over_taken = commits = given_up = 0
for n in range(rounds):
    hold, over = sql(f"""
        truncate holds, log;
        insert into holds (until) values (null);
        insert into holds (until) values (clock_timestamp() + interval '{60 + pause} ms')
          returning id || ' ' || extract(epoch from until);""")
    people = [threading.Thread(target=ada, args=(hold, float(over), plan()))]
    people += [threading.Thread(target=customer, args=(float(over), plan())) for _ in range(3)]
    for person in people:
        person.start()
    for person in people:
        person.join()
    same, saved, gone, rows, sold, taken = sql(replay)[0].split("|")
    if same != "t":
        sys.exit("the log's end isn't what the table holds")
    commits += int(saved)
    given_up += int(gone)
    most[int(rows), int(sold), int(taken)] += 1
    over_sold += int(sold) > 2
    over_taken += int(taken) > 2

print(f"  rounds {rounds}, commits {commits}, holds given up {given_up}")
print(f"  rounds with more than 2 sold: {over_sold}; with more than 2 sold and held: {over_taken}")
print("  most (rows, sold, sold and held) in a round: "
      + ", ".join(f"{key} x{count}" for key, count in sorted(most.items())))
for (what, status, code), count in sorted(answers.items()):
    print(f"  {what} {status} {code} x{count}".rstrip())
