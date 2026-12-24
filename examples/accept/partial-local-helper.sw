-- A handler written once for every row `e`, whose clauses call a callback in
-- `e` through a local helper with no written type. The helper is partial just
-- when `e` is, so the handler takes a program that might not finish, as it
-- does when the clause calls the callback itself (SW-7863).
import Std (IO, List, Nat)

ability Ask where
  ask: () → {Ask} Nat

ability Log where
  log: Text → {Log} ()

-- The lines `prog` logs, in order.
def Log.lines (prog: () → {Log | e} ()): {e} List Text :=
  handle prog() with
    | return _ => []
    | Log.log line, resume =>
      let later := resume ()
      [line, ..later]

-- Answers the asks 0, 1, 2, …, saying so each time.
def Ask.telling (say: Text → {e} ()) (prog: () → {Ask | e} a): {e} a :=
  let told := (count: Nat) =>
    say "asked ${count}"
    count
  let run: Nat → {e} a :=
    handle prog() with
      | return result => _ => result
      | Ask.ask _, resume => count => resume (told count) (count + 1)
  run 0

-- A helper that calls another, and that works out what to say by a `match`.
def Ask.counting (say: Text → {e} ()) (prog: () → {Ask | e} a): {e} a :=
  let note := text => say "note: ${text}"
  let told := (count: Nat) =>
    match count with
      | 0 => note "first"
      | Succ before =>
        note "again"
        note "after ${before}"
    count
  let run: Nat → {e} a :=
    handle prog() with
      | return result => _ => result
      | Ask.ask _, resume => count => resume (told count) (count + 1)
  run 0

-- A helper that returns a function, called under a `match`.
def Ask.choosing (say: Text → {e} ()) (prog: () → {Ask | e} a): {e} a :=
  let teller := (greeting: Text) =>
    (count: Nat) =>
      say "${greeting} ${count}"
      count
  let run: Nat → {e} a :=
    handle prog() with
      | return result => _ => result
      | Ask.ask _, resume => count =>
        match count with
          | 0 => resume (teller "hello" count) 1
          | Succ _ => resume (teller "more" count) (count + 1)
  run 0

def twice (act: Nat → {e} Nat) (n: Nat): {e} Nat :=
  let first := act n
  act (first + 10)

-- A helper passed on as an argument.
def Ask.repeating (say: Text → {e} ()) (prog: () → {Ask | e} a): {e} a :=
  let told := (count: Nat) =>
    say "asked ${count}"
    count
  let run: Nat → {e} a :=
    handle prog() with
      | return result => _ => result
      | Ask.ask _, resume => count => resume (twice told count) (count + 1)
  run 0

-- A helper that says nothing is total, whatever `e` is, and can be used where
-- only total code can go.
def Ask.plain (say: Text → {e} ()) (prog: () → {Ask | e} a): {e} a :=
  let answer := () => Ask.ask () + 100
  let shifted: Nat :=
    handle answer() with
      | return n => n
      | Ask.ask _, resume => resume 5
  say "from ${shifted}"
  handle prog() with
    | return result => result
    | Ask.ask _, resume => resume shifted

-- Asks until an answer is at least `limit`: nothing shows that it stops.
def askUntil (limit: Nat): {Ask, Partial} Nat :=
  let answer := Ask.ask ()
  if answer ≥ limit then answer else askUntil limit

def logged (handler: (Text → {Log, Partial} ()) → {Log, Partial} Nat): {Partial} List Text := Log.lines (() =>
  let last := handler (line => Log.log line)
  Log.log "last ${last}")

test "a helper" := logged (say => Ask.telling say (() => askUntil 2)) == ["asked 0", "asked 1", "asked 2", "last 2"]
test "a helper calling a helper" :=
  logged (say => Ask.counting say (() => askUntil 1)) == ["note: first", "note: again", "note: after 0", "last 1"]
test "a helper returning a function" :=
  logged (say => Ask.choosing say (() => askUntil 1)) == ["hello 0", "more 1", "last 1"]
test "a helper passed on" := logged (say => Ask.repeating say (() => askUntil 10)) == ["asked 0", "asked 10", "last 10"]
test "a total helper" := logged (say => Ask.plain say (() => askUntil 50)) == ["from 105", "last 105"]

-- Total callers are total still: this is an ordinary `Nat`, and computes.
def finished: Nat := Ask.telling (_ => ()) (() => Ask.ask () + Ask.ask ())

theorem finished_is_one: finished = 1 := byComputing

def main(): {IO, Partial} () :=
  let last := Ask.telling (line => IO.print line) (() => askUntil 3)
  IO.print "last ${last}"
