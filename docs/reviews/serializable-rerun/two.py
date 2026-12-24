"""Two connections to one Postgres, interleaved on purpose (SW-7966).

  python3 two.py PORT > two.txt

Each scenario is run at Read Committed and at Serializable (and some with
`for update`). A line is `NAME> statement` and what came back; `!! CODE` is an
error, on the statement printed just above it. After a 40001 or 40P01 the
loser's body is run again from its beginning, as a function.
"""
import socket, sys, threading, time
from pgwire import Conn, Lost

PORT = int(sys.argv[1])


def say(text=""):
    print(text, flush=True)


class Refused(Exception):
    pass


class Failed(Exception):
    def __init__(self, code, text, where):
        self.code, self.text, self.where = code, text, where


def show(conn, sql, answer):
    rows, tag, code, text, status = answer
    if code:
        say(f"  {conn.name}> {sql}\n      !! {code} {text}   [block: {status}]")
    else:
        say(f"  {conn.name}> {sql}    -> {rows if rows else tag}")


def run(conn, sql):
    """One statement; an error is raised with the statement it arrived on."""
    answer = conn.q(sql)
    show(conn, sql, answer)
    if answer[2]:
        raise Failed(answer[2], answer[3], sql)
    return answer[0]


def start(conn, sql):
    conn.send(sql)
    waits = conn.blocked()
    say(f"  {conn.name}> {sql}    ... {'WAITS' if waits else 'answered at once'}")


def finish(conn, sql):
    answer = conn.wait()
    show(conn, "(the waiting) " + sql, answer)
    if answer[2]:
        raise Failed(answer[2], answer[3], sql)
    return answer[0]


def admin(sqls):
    conn = Conn("admin", PORT)
    out = None
    for sql in sqls:
        rows, tag, code, text, _ = conn.q(sql)
        if code:
            raise SystemExit(f"admin: {sql}: {code} {text}")
        out = rows
    conn.close()
    return out


def begin(level):
    return "begin isolation level " + level


def again(conn, level, body, name):
    """The loser's body from its beginning, in a new transaction."""
    conn.q("rollback")
    say(f"  -- {conn.name} runs its body again")
    try:
        run(conn, begin(level))
        result = body(conn)
        run(conn, "commit")
        say(f"  -- {conn.name}'s second run: {result}")
    except Refused as refusal:
        run(conn, "commit")
        say(f"  -- {conn.name}'s second run refuses: {refusal}")


def step(conn, sql, loser, where):
    """A statement that may be the one a failure arrives on."""
    try:
        return run(conn, sql)
    except Failed as failed:
        loser.append((conn, failed, where))
        return None


# 1. Two bookings of the last seat: the rule is a count, which no row holds.
def booking_setup():
    admin(["drop table if exists bookings, events", "create table events (id bigint primary key, seats bigint not null)",
           "create table bookings (id bigint generated always as identity primary key, event bigint not null, who text not null)",
           "create index on bookings (event)", "insert into events values (1, 1)"])


def book(who, lock):
    def body(conn):
        seats = run(conn, "select seats from events where id = 1" + (" for update" if lock else ""))[0][0]
        taken = run(conn, "select count(*) from bookings where event = 1")[0][0]
        if int(taken) >= int(seats):
            raise Refused("no seats left")
        run(conn, f"insert into bookings (event, who) values (1, '{who}')")
        return "booked"
    return body


def booking(level, lock, early_commit):
    say(f"\n== 1. the last seat, {level}{', for update' if lock else ''}{', A commits before B writes' if early_commit else ''}")
    booking_setup()
    a, b, loser = Conn("A", PORT), Conn("B", PORT), []
    run(a, begin(level)); run(b, begin(level))
    run(a, "select seats from events where id = 1" + (" for update" if lock else ""))
    if lock:
        sql = "select seats from events where id = 1 for update"
        start(b, sql)
        run(a, "select count(*) from bookings where event = 1")
        run(a, "insert into bookings (event, who) values (1, 'ada')")
        run(a, "commit")
        try:
            finish(b, sql)
            taken = run(b, "select count(*) from bookings where event = 1")[0][0]
            if int(taken) >= 1:
                say("  -- B refuses: no seats left"); run(b, "commit")
            else:
                run(b, "insert into bookings (event, who) values (1, 'bob')"); run(b, "commit")
        except Failed as failed:
            say(f"  -- {failed.code} arrived on B's statement: {failed.where}")
            again(b, level, book("bob", lock), "B")
    else:
        run(b, "select seats from events where id = 1")
        run(a, "select count(*) from bookings where event = 1")
        run(b, "select count(*) from bookings where event = 1")
        run(a, "insert into bookings (event, who) values (1, 'ada')")
        if early_commit:
            run(a, "commit")
        if step(b, "insert into bookings (event, who) values (1, 'bob')", loser, "a statement") is not None:
            if not early_commit:
                step(a, "commit", loser, "COMMIT")
            if not loser:
                step(b, "commit", loser, "COMMIT")
        elif not early_commit:
            step(a, "commit", loser, "COMMIT")
        for conn, failed, where in loser:
            say(f"  -- {failed.code} arrived on {conn.name}'s {where}")
            again(conn, level, book("bob" if conn is b else "ada", lock), conn.name)
    say(f"  => bookings for 1 seat: {admin(['select who from bookings order by id'])}")
    a.close(); b.close()


# 2. Two inserts with one code, each after looking: with a unique index and without.
def codes(level, unique):
    say(f"\n== 2. one code twice, {level}, {'a unique index' if unique else 'no constraint'}")
    admin(["drop table if exists vouchers", f"create table vouchers (code text {'unique' if unique else ''}, who text)"]
          + ([] if unique else ["create index on vouchers (code)"]))

    def body(who):
        def inner(conn):
            if run(conn, "select who from vouchers where code = 'XMAS'"):
                raise Refused("the code is taken")
            run(conn, f"insert into vouchers values ('XMAS', '{who}')")
            return "claimed"
        return inner

    a, b, loser = Conn("A", PORT), Conn("B", PORT), []
    run(a, begin(level)); run(b, begin(level))
    run(a, "select who from vouchers where code = 'XMAS'")
    run(b, "select who from vouchers where code = 'XMAS'")
    run(a, "insert into vouchers values ('XMAS', 'ada')")
    sql = "insert into vouchers values ('XMAS', 'bob')"
    start(b, sql)
    run(a, "commit")
    try:
        finish(b, sql)
        step(b, "commit", loser, "COMMIT")
    except Failed as failed:
        loser.append((b, failed, "a statement (the insert)"))
    for conn, failed, where in loser:
        say(f"  -- {failed.code} arrived on {conn.name}'s {where}")
        if failed.code in ("40001", "40P01"):
            again(conn, level, body("bob"), conn.name)
        else:
            conn.q("rollback")
            say("  -- not a code to run again on: the body is told, or the insert has a savepoint round it")
    say(f"  => holders of XMAS: {admin(['select who from vouchers'])}")
    a.close(); b.close()


# 3. A rule across rows that no constraint says: somebody stays on call.
def oncall(level, lock):
    say(f"\n== 3. somebody stays on call, {level}{', for update' if lock else ''}")
    admin(["drop table if exists doctors", "create table doctors (name text primary key, on_call boolean not null)",
           "insert into doctors values ('ada', true), ('bob', true)"])
    look = "select name from doctors where on_call" + (" for update" if lock else "")

    def leave(who):
        def body(conn):
            if len(run(conn, look)) < 2:
                raise Refused("nobody else is on call")
            run(conn, f"update doctors set on_call = false where name = '{who}'")
            return "off call"
        return body

    a, b, loser = Conn("A", PORT), Conn("B", PORT), []
    run(a, begin(level)); run(b, begin(level))
    run(a, look)
    if lock:
        start(b, look)
        run(a, "update doctors set on_call = false where name = 'ada'")
        run(a, "commit")
        try:
            rows = finish(b, look)
            if len(rows) < 2:
                say("  -- B refuses: nobody else is on call"); run(b, "commit")
            else:
                run(b, "update doctors set on_call = false where name = 'bob'"); run(b, "commit")
        except Failed as failed:
            say(f"  -- {failed.code} arrived on B's statement: {failed.where}")
            again(b, level, leave("bob"), "B")
    else:
        run(b, look)
        run(a, "update doctors set on_call = false where name = 'ada'")
        if step(b, "update doctors set on_call = false where name = 'bob'", loser, "a statement") is not None:
            step(a, "commit", loser, "COMMIT")
            if not loser:
                step(b, "commit", loser, "COMMIT")
        for conn, failed, where in loser:
            say(f"  -- {failed.code} arrived on {conn.name}'s {where}")
            again(conn, level, leave("bob" if conn is b else "ada"), conn.name)
    say(f"  => on call: {admin(['select name from doctors where on_call'])}")
    a.close(); b.close()


# 4. A report that only reads, beside two writers (the documentation's wiki example of
# receipts and a batch number). The report of a closed batch must never change afterwards.
def report(level, mode, commit_first):
    say(f"\n== 4. a read-only report, {level}, the report {mode}{', the receipt commits before the report reads receipts' if commit_first else ''}")
    admin(["drop table if exists receipts, control", "create table control (batch bigint not null)",
           "create table receipts (id bigint generated always as identity primary key, batch bigint not null, amount bigint not null)",
           "create index on receipts (batch)", "insert into control values (1)", "insert into receipts (batch, amount) values (1, 10)"])
    t1, t2, t3, loser = Conn("receipt", PORT), Conn("close", PORT), Conn("report", PORT), []
    run(t1, begin(level))
    batch = run(t1, "select batch from control")[0][0]
    run(t1, f"insert into receipts (batch, amount) values ({batch}, 100)")
    run(t2, begin(level)); run(t2, "update control set batch = batch + 1"); run(t2, "commit")
    opener = begin(level) + (" read only deferrable" if mode == "deferrable" else " read only" if mode == "read only" else "")
    seen = None
    if mode == "deferrable":
        run(t3, opener)
        sql = "select batch from control"
        start(t3, sql)
        step(t1, "commit", loser, "COMMIT")
        finish(t3, sql)
        seen = run(t3, "select coalesce(sum(amount), 0) from receipts where batch = 1")
        run(t3, "commit")
    else:
        run(t3, opener)
        step(t3, "select batch from control", loser, "a statement")
        if commit_first:
            step(t1, "commit", loser, "COMMIT")
        seen = step(t3, "select coalesce(sum(amount), 0) from receipts where batch = 1", loser, "a statement (its second read)")
        if not loser:
            step(t3, "commit", loser, "COMMIT")
        if not commit_first:
            step(t1, "commit", loser, "COMMIT")
    for conn, failed, where in loser:
        say(f"  -- {failed.code} arrived on {conn.name}'s {where}")
        conn.q("rollback")
        if conn is t1:
            say("  -- the receipt's body again:")
            run(t1, begin(level))
            batch = run(t1, "select batch from control")[0][0]
            run(t1, f"insert into receipts (batch, amount) values ({batch}, 100)")
            run(t1, "commit")
        else:
            say("  -- the report's body again:")
            run(t3, begin(level))
            run(t3, "select batch from control")
            seen = run(t3, "select coalesce(sum(amount), 0) from receipts where batch = 1")
            run(t3, "commit")
    now = admin(["select coalesce(sum(amount), 0) from receipts where batch = 1"])
    say(f"  => the report said batch 1 was closed with {seen}; batch 1 now holds {now}")
    for conn in (t1, t2, t3):
        conn.close()


# 5. A deadlock: two transfers that take the same two rows in opposite orders.
def deadlock(level):
    say(f"\n== 5. a deadlock, {level}")
    admin(["drop table if exists accounts", "create table accounts (id bigint primary key, pence bigint not null)",
           "insert into accounts values (1, 100), (2, 100)"])

    def transfer(src, dst):
        def body(conn):
            run(conn, f"update accounts set pence = pence - 10 where id = {src}")
            run(conn, f"update accounts set pence = pence + 10 where id = {dst}")
            return "moved"
        return body

    a, b = Conn("A", PORT), Conn("B", PORT)
    run(a, begin(level)); run(b, begin(level))
    run(a, "update accounts set pence = pence - 10 where id = 1")
    run(b, "update accounts set pence = pence - 10 where id = 2")
    first = "update accounts set pence = pence + 10 where id = 2"
    start(a, first)
    second = "update accounts set pence = pence + 10 where id = 1"
    began = time.time()
    start(b, second)
    try:
        finish(b, second)
        say("  -- B was let through")
        run(b, "commit")
        victim = None
    except Failed as failed:
        say(f"  -- {failed.code} arrived on B's statement, {time.time() - began:.1f} s after it was sent (deadlock_timeout is 1 s)")
        victim = (b, transfer(2, 1), failed.code)
        b.q("rollback")
    try:
        finish(a, first)
        run(a, "commit")
    except Failed as failed:
        say(f"  -- {failed.code} arrived on A's statement")
        victim = (a, transfer(1, 2), failed.code)
        a.q("rollback")
        if b.q("select 1")[4] == "T":
            run(b, "commit")
    if victim:
        conn, body, code = victim
        tries = 0
        while True:
            tries += 1
            try:
                again(conn, level, body, conn.name)
                break
            except Failed as failed:
                say(f"  -- the second run met {failed.code} on: {failed.where}")
                if tries > 3:
                    break
    say(f"  => accounts: {admin(['select id, pence from accounts order by id'])}")
    a.close(); b.close()


# 6. The connection lost during COMMIT. A relay between the client and the server
# either swallows COMMIT and hangs up, or passes it on and hangs up before the answer:
# the client sees the same thing both times.
def relay(listener, passes):
    caller, _ = listener.accept()
    server = socket.create_connection(("127.0.0.1", PORT))

    mute = []

    def back():
        try:
            while True:
                data = server.recv(65536)
                if not data or mute:
                    break
                caller.sendall(data)
        except OSError:
            pass

    threading.Thread(target=back, daemon=True).start()
    while True:
        data = caller.recv(65536)
        if not data:
            break
        if b"commit" in data:
            mute.append(True)
            if passes:
                server.sendall(data)
                time.sleep(0.5)
            caller.close(); server.close()
            return
        server.sendall(data)


def lost_commit(passes, rerun):
    say(f"\n== 6. the connection lost at COMMIT; the relay {'passed COMMIT on' if passes else 'swallowed COMMIT'}{'; the body is run again blindly' if rerun else ''}")
    booking_setup()
    admin(["update events set seats = 2"])
    listener = socket.socket()
    listener.bind(("127.0.0.1", 0)); listener.listen(1)
    threading.Thread(target=relay, args=(listener, passes), daemon=True).start()
    a = Conn("A", listener.getsockname()[1])
    run(a, begin("serializable"))
    book("ada", False)(a)
    a.send("commit")
    try:
        a.wait()
        say("  A> commit    -> answered?!")
    except (Lost, OSError) as lost:
        say(f"  A> commit\n      !! no answer: {lost}")
    time.sleep(0.8)
    say(f"  => bookings: {admin(['select who from bookings order by id'])}")
    if rerun:
        b = Conn("A'", PORT)
        run(b, begin("serializable"))
        try:
            say(f"  -- the body again: {book('ada', False)(b)}")
        except Refused as refusal:
            say(f"  -- the body again refuses: {refusal}")
        run(b, "commit")
        say(f"  => bookings: {admin(['select who from bookings order by id'])}")
        b.close()
    listener.close()


# 7. How often, in a small loop: two connections each booking a seat at one of four
# events with plenty of seats, their statements strictly alternating (the worst case),
# or one body after the other (no overlap).
def loop(level, rounds, overlap, rows, many=4):
    say(f"\n== 7. {rounds} rounds of two bookings, {level}, {'statements alternating' if overlap else 'one after the other'}, {rows} bookings there already over {many} events")
    admin(["drop table if exists bookings, events", "create table events (id bigint primary key, seats bigint not null)",
           "create table bookings (id bigint generated always as identity primary key, event bigint not null, who text not null)",
           "create index on bookings (event)", f"insert into events select n, 100000 from generate_series(1, {many}) n",
           f"insert into bookings (event, who) select 1 + n % {many}, 'old' from generate_series(1, {rows}) n", "analyze"])
    a, b = Conn("A", PORT), Conn("B", PORT)
    tally = {"committed": 0, "runs": 0, "most tries": 0, "same event: 40001 on a statement": 0, "same event: 40001 at COMMIT": 0,
             "other event: 40001 on a statement": 0, "other event: 40001 at COMMIT": 0, "rounds on the same event": 0}

    def body(conn, event):
        yield conn.q(begin(level))
        yield conn.q(f"select seats from events where id = {event}")
        yield conn.q(f"select count(*) from bookings where event = {event}")
        yield conn.q(f"insert into bookings (event, who) values ({event}, '{conn.name}')")
        yield ("commit", conn.q("commit"))

    import random
    rng = random.Random(7)
    for _ in range(rounds):
        events = {a: rng.randrange(1, 5) * (many // 4), b: rng.randrange(1, 5) * (many // 4)}
        same = "same event" if events[a] == events[b] else "other event"
        tally["rounds on the same event"] += events[a] == events[b]
        live = {conn: body(conn, events[conn]) for conn in (a, b)}
        tries = {a: 1, b: 1}
        tally["runs"] += 2

        def advance(conn):
            answer = next(live[conn])
            at_commit = answer[0] == "commit"
            if at_commit:
                answer = answer[1]
            if answer[2] == "40001":
                tally[f"{same}: 40001 {'at COMMIT' if at_commit else 'on a statement'}"] += 1
                conn.q("rollback")
                live[conn] = body(conn, events[conn]); tries[conn] += 1; tally["runs"] += 1
            elif answer[2]:
                raise SystemExit(f"unexpected {answer[2]} {answer[3]}")
            elif at_commit:
                tally["committed"] += 1
                del live[conn]

        if overlap:
            while live:
                for conn in list(live):
                    advance(conn)
        else:
            for conn in (a, b):
                while conn in live:
                    advance(conn)
        tally["most tries"] = max(tally["most tries"], tries[a], tries[b])
    say(f"  => the count's plan: {admin([f'explain select count(*) from bookings where event = {many // 4}'])[-1][0].strip()}")
    total = admin(["select count(*) from bookings where who <> 'old'"])
    say(f"  => {tally}")
    say(f"  => statements sent, rollbacks included: {a.trips + b.trips} for {total[0][0]} bookings saved ({2 * rounds} asked for; 5 each when nothing is run again)")
    a.close(); b.close()


# 8. A refusal decided on what was read. The report refuses ("batch 1 closed under 50") and
# its transaction ends by ROLLBACK, by COMMIT, or by ROLLBACK TO a savepoint taken before
# its first read and then COMMIT.
def refusal(ending):
    say(f"\n== 8. a refusal on what was read, serializable; the refusing transaction ends with {ending}")
    admin(["drop table if exists receipts, control", "create table control (batch bigint not null)",
           "create table receipts (id bigint generated always as identity primary key, batch bigint not null, amount bigint not null)",
           "create index on receipts (batch)", "insert into control values (1)", "insert into receipts (batch, amount) values (1, 10)"])
    t1, t2, t3 = Conn("receipt", PORT), Conn("close", PORT), Conn("report", PORT)
    run(t1, begin(SER))
    batch = run(t1, "select batch from control")[0][0]
    run(t1, f"insert into receipts (batch, amount) values ({batch}, 100)")
    run(t2, begin(SER)); run(t2, "update control set batch = batch + 1"); run(t2, "commit")
    run(t3, begin(SER))
    if ending.startswith("ROLLBACK TO"):
        run(t3, "savepoint body")
    run(t3, "select batch from control")
    seen = run(t3, "select coalesce(sum(amount), 0) from receipts where batch = 1")[0][0]
    say(f"  -- the report refuses: batch 1 is closed with {seen}, under the 50 needed")
    for sql in {"ROLLBACK": ["rollback"], "COMMIT": ["commit"], "ROLLBACK TO, then COMMIT": ["rollback to savepoint body", "commit"]}[ending]:
        run(t3, sql)
    try:
        run(t1, "commit")
    except Failed as failed:
        say(f"  -- {failed.code} arrived on the receipt's COMMIT; its body again:")
        t1.q("rollback")
        run(t1, begin(SER))
        batch = run(t1, "select batch from control")[0][0]
        run(t1, f"insert into receipts (batch, amount) values ({batch}, 100)")
        run(t1, "commit")
    now = admin(["select coalesce(sum(amount), 0) from receipts where batch = 1"])[0][0]
    say(f"  => refused because closed batch 1 held {seen}; closed batch 1 holds {now}: the refusal was {'RIGHT' if seen == now else 'WRONG'}")
    for conn in (t1, t2, t3):
        conn.close()


# 9. Can a savepoint rescue a transaction after a 40001 on a statement?
def rescue():
    say("\n== 9. after 40001 on a statement: ROLLBACK TO a savepoint and go on?")
    booking_setup()
    a, b = Conn("A", PORT), Conn("B", PORT)
    run(a, begin(SER)); run(b, begin(SER))
    run(b, "savepoint part")
    run(a, "select count(*) from bookings where event = 1"); run(b, "select count(*) from bookings where event = 1")
    run(a, "insert into bookings (event, who) values (1, 'ada')"); run(a, "commit")
    for sql in ["insert into bookings (event, who) values (1, 'bob')", "rollback to savepoint part",
                "select count(*) from bookings where event = 1", "insert into bookings (event, who) values (1, 'bob')", "commit"]:
        answer = b.q(sql)
        show(b, sql, answer)
    say(f"  => bookings for 1 seat: {admin(['select who from bookings order by id'])}")
    a.close(); b.close()


# 10. A clash on a unique index that the transaction did not look for first.
def clash(how):
    say(f"\n== 10. one code twice, serializable, a unique index, nobody looks first; B inserts with {how}")
    admin(["drop table if exists vouchers", "create table vouchers (code text unique, who text)"])
    a, b = Conn("A", PORT), Conn("B", PORT)
    run(a, begin(SER)); run(b, begin(SER))
    run(b, "select count(*) from vouchers")
    run(a, "insert into vouchers values ('XMAS', 'ada')")
    plain = how == "a plain insert in a savepoint"
    sql = "insert into vouchers values ('XMAS', 'bob')" + ("" if plain else " on conflict do nothing returning who")
    if plain:
        run(b, "savepoint clash")
    start(b, sql)
    run(a, "commit")
    answer = b.wait()
    show(b, "(the waiting) " + sql, answer)
    if answer[2] == "23505":
        run(b, "rollback to savepoint clash")
        say("  -- B is told the code is taken, and looks:")
        run(b, "select who from vouchers where code = 'XMAS'")
        say("  -- taken, by a row B cannot see: in no order of A and B does that happen")
        answer = b.q("commit")
        show(b, "commit", answer)
    elif answer[2] == "40001":
        b.q("rollback")
        say("  -- B's body again:")
        run(b, begin(SER)); run(b, "select count(*) from vouchers")
        rows = run(b, sql)
        say(f"  -- no row came back, so the code is taken: {not rows}")
        run(b, "select who from vouchers where code = 'XMAS'")
        run(b, "commit")
    a.close(); b.close()


RC, SER = "read committed", "serializable"
say(admin(["select version()"])[0][0])
booking(RC, False, False); booking(SER, False, False); booking(SER, False, True); booking(RC, True, False); booking(SER, True, False)
codes(RC, False); codes(SER, False); codes(RC, True); codes(SER, True)
oncall(RC, False); oncall(SER, False); oncall(RC, True); oncall(SER, True)
report(RC, "plain", False); report("repeatable read", "plain", False); report(SER, "plain", False); report(SER, "read only", False)
report(SER, "read only", True); report(SER, "deferrable", False)
deadlock(RC); deadlock(SER)
lost_commit(False, False); lost_commit(True, False); lost_commit(True, True)
loop(RC, 200, True, 0); loop(SER, 200, False, 0); loop(SER, 200, True, 0); loop(SER, 200, True, 20000); loop(SER, 200, True, 20000, 2000)
refusal("ROLLBACK"); refusal("COMMIT"); refusal("ROLLBACK TO, then COMMIT")
rescue()
clash("a plain insert in a savepoint"); clash("on conflict do nothing")
