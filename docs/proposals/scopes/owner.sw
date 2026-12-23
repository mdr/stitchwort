-- Option B (docs/proposals/scopes.md §3.2): the handler at the edge owns the
-- files. It notes each one it opens, refuses a close or a write on one that
-- isn't open, and closes what is left when the program ends, newest first.
-- The program is the one in closing.sw, `closing` and all; only the handler
-- differs. The law at the end is proved for every program, whatever handlers
-- it has inside.
namespace Owner

import Std (Empty, Eq, Fail, List, Nat, Result, Text)

ability Files where
  -- a handle on the named file
  open: Text → {Files} Nat

  write: (Nat, Text) → {Files} ()

  close: Nat → {Files} ()

--| Stops the program where it stands: its handler never resumes.
ability Stop where
  now: Text → {Stop} Empty

ability Choose where
  either: () → {Choose} Bool

--| A program as the owner sees it, every other ability in it handled: the
--| file operations it performs, each with the rest of the program.
type Script (a: Type): Type =
  | Done (result: a)
  | Open (name: Text) (rest: Nat → Script a)
  | Write (file: Nat) (row: Text) (rest: () → Script a)
  | Close (file: Nat) (rest: () → Script a)

def script (prog: () → {Files} a): Script a :=
  handle prog() with
    | return result => Done result
    | Files.open name, resume => Open name (file => resume file)
    | Files.write entry, resume => Write entry.fst entry.snd (unit => resume unit)
    | Files.close file, resume => Close file (unit => resume unit)

--| What a run did: `opened` and `closed` count the files really opened and
--| really closed, refusals left out.
type Run (a: Type) = { result: a, log: List Text, opened: Nat, closed: Nat }

--| Runs a script holding the files in `open`, newest first; `next` is the
--| next handle to give out and `log` what has happened so far.
def own: Script a → (open: List Nat) → (next: Nat) → (log: List Text) → Run a
  | Done result, open, _, log =>
    { result, log = log ++ open.map (file => "close ${file}, left open"), opened = 0, closed = open.length }
  | Open name rest, open, next, log =>
    let after := own (rest next) [next, ..open] (next + 1) (log ++ ["open ${name} as ${next}"])
    { after | opened = after.opened + 1 }
  | Write file row rest, open, next, log =>
    let refused := if file ∈ open then "" else " refused: not open"
    own (rest ()) open next (log ++ ["write ${row} to ${file}${refused}"])
  | Close file rest, open, next, log =>
    if file ∈ open then
      let after := own (rest ()) (open.removeFirst file) next (log ++ ["close ${file}"])
      { after | closed = after.closed + 1 }
    else own (rest ()) open next (log ++ ["close ${file} refused: not open"])

--| Runs `prog` with nothing open at the start.
def owning (prog: () → {Files} a): Run a := own (script prog) [] 1 []

-- The program, as in closing.sw

def closing (acquire: () → {Fail | r} h) (release: h → {Fail | r} ()) (body: h → {Fail | r} a): {Fail | r} a :=
  let held := acquire ()
  let outcome := Fail.toResult (() => body held)
  release held
  match outcome with
    | Ok result => result
    | Err why => Fail.fail why

def withFile (name: Text) (body: Nat → {Fail, Files | r} a): {Fail, Files | r} a :=
  closing (() => Files.open name) Files.close body

def stopped (prog: () → {Stop | e} Text): {e} Text :=
  handle prog() with
    | return result => result
    | Stop.now why, _ => "stopped: ${why}"

def bothWays (prog: () → {Choose | e} a): {e} List a :=
  handle prog() with
    | return result => [result]
    | Choose.either (), resume => resume True ++ resume False

--| The log, and the counts of files opened and closed.
def Run.seen (run: Run a): (List Text, Nat, Nat) := (run.log, run.opened, run.closed)

test "normal return: as before, and the owner has nothing left to do" :=
  (owning (() =>
    Fail.toResult (() =>
      withFile "ledger" (ledger =>
        Files.write (ledger, "row")
        "done")))).seen
    == (["open ledger as 1", "write row to 1", "close 1"], 1, 1)

test "a handler drops the body: the owner closes the file when the program ends" :=
  (owning (() =>
    stopped (() =>
      Fail.orElse "failed" (() =>
        withFile "ledger" (ledger =>
          Files.write (ledger, "row")
          let _: () := Empty.absurd (Stop.now "time limit")
          "done"))))).seen
    == (["open ledger as 1", "write row to 1", "close 1, left open"], 1, 1)

-- Not closed when the scope is left, though: the audit file stays open while
-- the rest of the program runs.
test "dropped early in a long program: closed at the end, not at the drop" :=
  (owning (() =>
    let first := stopped (() =>
      Fail.orElse "failed" (() =>
        withFile "audit" (audit =>
          let _: () := Empty.absurd (Stop.now "time limit")
          "done")))
    let ledger := Files.open "ledger"
    Files.write (ledger, first)
    Files.close ledger)).seen
    == (
      ["open audit as 1", "open ledger as 2", "write stopped: time limit to 2", "close 2", "close 1, left open"],
      2,
      2
    )

-- One real close. The second branch finds the file shut: its write is
-- refused, where closing.sw wrote to a file it had closed.
test "a handler outside resumes the body twice: closed once, and the second branch is refused" :=
  (owning (() =>
    bothWays (() =>
      Fail.orElse "failed" (() =>
        withFile "ledger" (ledger =>
          let row := if Choose.either () then "this" else "that"
          Files.write (ledger, row)
          row))))).seen
    == (
      ["open ledger as 1", "write this to 1", "close 1", "write that to 1 refused: not open",
        "close 1 refused: not open"],
      1,
      1
    )

test "two scopes dropped at once: closed newest first" :=
  (owning (() =>
    stopped (() =>
      Fail.orElse "failed" (() =>
        withFile "ledger" (ledger =>
          withFile "audit" (audit =>
            let _: () := Empty.absurd (Stop.now "time limit")
            "done")))))).seen
    == (["open ledger as 1", "open audit as 2", "close 2, left open", "close 1, left open"], 2, 2)

test "no scope at all, a file opened and forgotten: closed at the end" :=
  (owning (() =>
    let ledger := Files.open "ledger"
    Files.write (ledger, "row"))).seen
    == (["open ledger as 1", "write row to 1", "close 1, left open"], 1, 1)

test "a handle the program made up: refused" :=
  (owning (() =>
    Files.close 7
    Files.write (7, "row"))).seen
    == (["close 7 refused: not open", "write row to 7 refused: not open"], 0, 0)

-- The law

--| However a script goes on, it closes what it opens from here on, and the
--| files it was holding too. By recursion on the script: an open adds one to
--| each side, and a close that is not refused takes one file off the list
--| (`List.lengthRemoveFirst`) and counts one.
theorem Script.closesWhatItHolds ∀ (s: Script a) (open: List Nat) (next: Nat) (log: List Text):
    (own s open next log).closed = (own s open next log).opened + open.length :=
  match s with
    | Done result => byComputing
    | Open name rest =>
      arithmetic [Script.closesWhatItHolds (rest next) [next, ..open] (next + 1) (log ++ ["open ${name} as ${next}"])]
    | Write file row rest =>
      let refused := if file ∈ open then "" else " refused: not open"
      Script.closesWhatItHolds (rest ()) open next (log ++ ["write ${row} to ${file}${refused}"])
    | Close file rest =>
      match isOpen: (List.decMem file open).holds with
        | True =>
          arithmetic [
            Script.closesWhatItHolds (rest ()) (open.removeFirst file) next (log ++ ["close ${file}"]),
            List.lengthRemoveFirst open file ((List.decMem file open).sound isOpen)
          ]
        | False => Script.closesWhatItHolds (rest ()) open next (log ++ ["close ${file} refused: not open"])

--| Opened as often as closed: in a program that performs only `Files`, with any
--| handlers at all inside it, the files really closed, by the program or by
--| the owner at the end, number the files opened.
theorem balanced ∀ (prog: () → {Files} a): (owning prog).closed = (owning prog).opened :=
  Eq.trans (Script.closesWhatItHolds (script prog) [] 1 []) (Nat.addZero (owning prog).opened)
