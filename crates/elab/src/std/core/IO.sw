--| The `IO` ability and [`IO.simulate`], which interprets it as
--| data.
-- Loaded with the core: The runner calls `Std.Pair.fst (Std.IO.simulate ...)`,
-- and `IO` is a registry built-in (docs/proposals/prelude-slim.md §2.1).

-- Input and output (docs/proposals/text-and-io.md, Part 2)

--| What [`IO.console`] reports: whether standard input and output are
--| terminals, and the terminal's size, 0 by 0 when it isn't known.
-- (docs/proposals/terminal-io.md §4.2)
-- A registry built-in, so the runners can build it.
type Console = {
  inputIsTerminal: Bool,
  outputIsTerminal: Bool,
  columns: Nat,
  rows: Nat
}

--| Plain data: what crosses to the host and back through [`IO.host`], with
--| no functions, proofs or types of a program's own in it. A record or a
--| list is `Items`, and a choice is `Items [Number tag, …]`. `Bytes` is
--| what a file or a connection holds, carried as it is. A library's
--| wrapper builds the argument and takes the answer apart with a `match`
--| that has a last arm, so an answer of the wrong shape becomes the
--| wrapper's own error or default. In an argument, `Items` may nest 128
--| deep; a deeper one stops the run.
-- (docs/proposals/host-abilities.md §4.1)
-- A registry built-in, so the runners can read and build it.
type Host.Wire =
  | Absent -- no argument; no answer
  | Number (value: Int)
  | Words (text: Text)
  | Items (items: List Host.Wire)
  | Bytes (bytes: Bytes)

--| Input and output on the console: printing, reading lines and bytes, and the terminal. Only a host interpreter performs these for real; in Stitchwort
--| code, [`IO.simulate`] interprets them as data. `console`, `keysMode`,
--| `readBytes` and `write` are what a terminal handler is built on. The host's
--| `print`, `readLine` and `readAll` leave keys mode first, if it's on.
--| `host` is how the library reaches the rest of the outside world (the
--| clock, the environment): [`Clock.real`] and [`Env.real`] are built on it,
--| and programs use those. Nothing stops a program calling `host` itself:
--| it reaches only the operations the runner has, and their names and
--| answers may change, so call the library's wrappers instead.
-- (docs/proposals/terminal-io.md §4, docs/proposals/host-abilities.md §4)
ability IO where
  print: Text → {IO} () -- writes the text, then a line ending
  readLine: () → {IO} Option Text -- None only at end of input
  readAll: () → {IO} Text -- the rest of the input, all at once
  console: () → {IO} Console -- whether input and output are terminals, and the size
  keysMode: Bool → {IO} () -- enter (True) or leave (False) keys mode
  readBytes: () → {IO} Option (List Nat) -- the bytes of one read; None at end of input
  write: Text → {IO} () -- the text with no line ending, then flush
  randomSeed: () → {IO} Nat -- a fresh 64-bit number each run, from the host's entropy; 0 in `IO.simulate`
  args: () → {IO} List Text -- the arguments after the program's name; none in `IO.simulate`
  printError: Text → {IO} () -- writes the text, then a line ending, on standard error; dropped by `IO.simulate`
  host: (Text, Host.Wire) → {IO} Host.Wire -- a host operation by name, such as "clock.now", on its argument; a name the runner doesn't have stops the run; `Absent` in `IO.simulate`

--| The number, if it is one that isn't negative; 0 otherwise.
def Host.Wire.asNat: (wire: Host.Wire) → Nat
  | Host.Wire.Number (OfNat n) => n
  | _ => 0

--| The text, if it is one.
def Host.Wire.asText: (wire: Host.Wire) → Option Text := match some | Host.Wire.Words text => text

--| The first line of scripted input, if there is one.
def IO.nextLine: (lines: List Text) → Option Text
  | [] => None
  | [line, .._] => Some line

--| All of the scripted input, as [`IO.readAll`] gives it: each line followed by a
--| line feed, as a real interpreter would read it.
def IO.restOf (ins: List Text): Text := MkText (List.concatMap ins (line => List.append (Text.toList line) ['\n']))

--| The UTF-8 encoding of a character: one to four bytes.
def Char.utf8 (c: Char): List Nat :=
  let n := Char.toNat c
  if Nat.leq n 127 then [n]
  else if Nat.leq n 2047 then [192 + n / 64, 128 + n % 64]
  else if Nat.leq n 65535 then [224 + n / 4096, 128 + n / 64 % 64, 128 + n % 64]
  else [240 + n / 262144, 128 + n / 4096 % 64, 128 + n / 64 % 64, 128 + n % 64]

--| All of the scripted input as [`IO.readBytes`] gives it, in one read: the
--| UTF-8 of [`IO.restOf`], or `None` once no lines remain.
def IO.bytesOf: (lines: List Text) → Option (List Nat)
  | [] => None
  | ins => Some (List.concatMap (Text.toList (IO.restOf ins)) Char.utf8)

--| [`IO.console`] under [`IO.simulate`]: no terminals, and the size isn't known.
def IO.noConsole: Console := { inputIsTerminal = False, outputIsTerminal = False, columns = 0, rows = 0 }

--| Runs a program against scripted input lines, recording what it prints.
--| Each [`IO.readLine`] takes the next one, and gives `None` once they're used up; [`IO.readAll`] takes all
--| that are left (see [`IO.restOf`]), after which [`IO.readLine`] gives `None` and
--| [`IO.readAll`] gives "". [`IO.readBytes`] also takes all that are left, as
--| UTF-8 in one read ([`IO.bytesOf`]), and gives `None` once nothing is. Records
--| each [`IO.print`] and [`IO.write`] payload, in order, with the result. A
--| payload is one entry even if it contains a line feed: a real interpreter
--| writes each `print` payload followed by a line ending. [`IO.console`] says
--| there's no terminal ([`IO.noConsole`]), [`IO.keysMode`] does nothing,
--| [`IO.randomSeed`] gives 0 and [`IO.args`] gives no arguments. What
--| [`IO.printError`] writes isn't recorded: it isn't the program's output.
--| Every [`IO.host`] operation answers `Absent`, which the library's
--| wrappers read as their failure or a zero.
-- The payloads are collected in reverse and turned round at the end, so a
-- long run doesn't build a deep chain of pending pairs.
def IO.simulateWith (seed: Nat) (input: List Text) (prog: () → {IO | e} a): {e} Pair (List Text) a :=
  let run: List Text → List Text → {e} Pair (List Text) a :=
    handle prog() with
      | return x => ins out => MkPair (List.reverseOnto out []) x
      | IO.print t, k => ins out => k() ins [t, ..out]
      | IO.readLine u, k => ins out => k (IO.nextLine ins) (List.tailOf ins) out
      | IO.readAll u, k => ins out => k (IO.restOf ins) [] out
      | IO.console u, k => ins out => k IO.noConsole ins out
      | IO.keysMode on, k => ins out => k() ins out
      | IO.readBytes u, k => ins out => k (IO.bytesOf ins) [] out
      | IO.write t, k => ins out => k() ins [t, ..out]
      | IO.randomSeed u, k => ins out => k seed ins out
      | IO.args u, k => ins out => k [] ins out
      | IO.printError t, k => ins out => k() ins out
      | IO.host call, k => ins out => k Host.Wire.Absent ins out
  run input []

--| `IO.simulateWith 0`: [`IO.randomSeed`] gives 0.
def IO.simulate (input: List Text) (prog: () → {IO | e} a): {e} Pair (List Text) a := IO.simulateWith 0 input prog
