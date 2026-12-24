-- A local helper with no written type that both performs an ability and calls
-- something in a row variable `e`: its row is `{Ask | e}`, whichever comes
-- first (SW-7883).
import Std (List, Nat)

ability Ask where
  ask: () → {Ask} Nat

ability Log where
  log: Text → {Log} ()

ability Count where
  tick: Nat → {Count} ()

def Ask.always (answer: Nat) (prog: () → {Ask | e} a): {e} a :=
  handle prog() with
    | return result => result
    | Ask.ask _, resume => resume answer

def Log.lines (prog: () → {Log | e} ()): {e} List Text :=
  handle prog() with
    | return _ => []
    | Log.log line, resume =>
      let later := resume ()
      [line, ..later]

def Count.total (prog: () → {Count | e} a): {e} Nat :=
  handle prog() with
    | return _ => 0
    | Count.tick n, resume =>
      let later := resume ()
      n + later

def sayFirst (say: Text → {e} ()) (n: Nat): {Ask | e} Nat :=
  let helper := (k: Nat) =>
    say "k ${k}"
    k + Ask.ask ()
  helper n + helper (n + 1)

def askFirst (say: Text → {e} ()) (n: Nat): {Ask | e} Nat :=
  let helper := (k: Nat) =>
    let answer := Ask.ask ()
    say "k ${k}"
    k + answer
  helper n + helper (n + 1)

-- Two abilities after the callback, one under a `match`.
def three (say: Text → {e} ()) (n: Nat): {Ask, Count | e} Nat :=
  let helper := k =>
    say "k ${k}"
    match k with
      | 0 => Ask.ask ()
      | Succ below =>
        Count.tick k
        below
  helper n + helper 0

-- The helper's ability handled in the definition: its row is `{e}`.
def handled (say: Text → {e} ()) (n: Nat): {e} Nat :=
  let helper := (k: Nat) =>
    say "k ${k}"
    k + Ask.ask ()
  Ask.always 7 (() => helper n)

-- A helper in a helper.
def deep (say: Text → {e} ()) (n: Nat): {Ask | e} Nat :=
  let outer := (k: Nat) =>
    let inner := (j: Nat) =>
      say "j ${j}"
      j + Ask.ask ()
    say "k ${k}"
    inner k
  outer n

test "the callback first" :=
  Log.lines (() =>
    let sum := Ask.always 10 (() => sayFirst (line => Log.log line) 1)
    Log.log "sum ${sum}")
    == ["k 1", "k 2", "sum 23"]
test "the ability first" :=
  Log.lines (() =>
    let sum := Ask.always 10 (() => askFirst (line => Log.log line) 1)
    Log.log "sum ${sum}")
    == ["k 1", "k 2", "sum 23"]
test "two abilities" := Count.total (() => Ask.always 10 (() => three (_ => ()) 4)) == 4
test "handled" := handled (_ => ()) 1 == 8
test "a helper in a helper" := Ask.always 10 (() => deep (_ => ()) 1) == 11

def climb (limit n: Nat): {Partial} Nat := if n ≥ limit then n else climb limit (n + 1)

test "a partial callback" :=
  Log.lines (() =>
    let told := handled (line => Log.log "${climb 3 0} ${line}") 1
    Log.log "told ${told}")
    == ["3 k 1", "told 8"]

-- The callback, then a call of the definition the helper is in, which nothing
-- shows to finish.
def countdown (say: Nat → {Partial | e} ()) (n: Nat): {Partial | e} Nat :=
  let next := (k: Nat) =>
    say k
    countdown say (k - 1) + 1
  if n == 0 then 0 else next n

test "a recursive helper" :=
  Log.lines (() =>
    let steps := countdown (n => Log.log "at ${n}") 2
    Log.log "steps ${steps}")
    == ["at 2", "at 1", "steps 2"]

theorem handled_is_eight: handled (_ => ()) 1 = 8 := byComputing
