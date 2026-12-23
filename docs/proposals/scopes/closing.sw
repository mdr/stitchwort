-- Option A (docs/proposals/scopes.md §3.1): "close this afterwards" as a
-- library function over abilities as they are. `closing` catches the one
-- failure it knows, `Fail`, closes, and fails again. The tests say what that
-- buys and what it can't see: a handler for any other ability that drops the
-- rest of the program, or runs it twice.
namespace Closing

import Std (Empty, Fail, List, Nat, Result, Text)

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

type Disk = { next: Nat, log: List Text }

def Disk.say (disk: Disk) (line: Text): Disk := { disk | log = disk.log ++ [line] }

--| Runs `prog` against a disk that only keeps a log of what was asked of it:
--| the log and the result.
def onDisk (prog: () → {Files | e} a): {e} (List Text, a) :=
  let go: Disk → {e} (List Text, a) :=
    handle prog() with
      | return result => disk => (disk.log, result)
      | Files.open name, resume => disk =>
        resume disk.next { next = disk.next + 1, log = disk.log ++ ["open ${name} as ${disk.next}"] }
      | Files.write entry, resume => disk => resume () (disk.say "write ${entry.snd} to ${entry.fst}")
      | Files.close file, resume => disk => resume () (disk.say "close ${file}")
  go { next = 1, log = [] }

--| `body` with what `acquire` gives, then `release` of it: also when `body`
--| fails, and then the failure carries on once `release` is done. A failure
--| in `release` replaces the body's.
def closing (acquire: () → {Fail | r} h) (release: h → {Fail | r} ()) (body: h → {Fail | r} a): {Fail | r} a :=
  let held := acquire ()
  let outcome := Fail.toResult (() => body held)
  release held
  match outcome with
    | Ok result => result
    | Err why => Fail.fail why

--| The small program of the paper: a row into the ledger, closed afterwards.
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

test "normal return: closed after the body" :=
  onDisk (() =>
    Fail.toResult (() =>
      withFile "ledger" (ledger =>
        Files.write (ledger, "row")
        "done")))
    == (["open ledger as 1", "write row to 1", "close 1"], Ok "done")

test "the body fails: closed, and the failure carries on" :=
  onDisk (() =>
    Fail.toResult (() =>
      withFile "ledger" (ledger =>
        Files.write (ledger, "row")
        let _: () := Fail.fail "no price"
        "done")))
    == (["open ledger as 1", "write row to 1", "close 1"], Err "no price")

-- `closing` has never heard of `Stop`, and can't have: the ability may be
-- declared in a package written later.
test "a handler for another ability drops the body: never closed" :=
  onDisk (() =>
    stopped (() =>
      Fail.orElse "failed" (() =>
        withFile "ledger" (ledger =>
          Files.write (ledger, "row")
          let _: () := Empty.absurd (Stop.now "time limit")
          "done"))))
    == (["open ledger as 1", "write row to 1"], "stopped: time limit")

test "a handler outside resumes the body twice: opened once, closed twice" :=
  onDisk (() =>
    bothWays (() =>
      Fail.orElse "failed" (() =>
        withFile "ledger" (ledger =>
          let row := if Choose.either () then "this" else "that"
          Files.write (ledger, row)
          row))))
    == (["open ledger as 1", "write this to 1", "close 1", "write that to 1", "close 1"], ["this", "that"])

-- The same handler inside the scope does no harm: both branches end before
-- the close.
test "a handler inside the body resumes twice: closed once" :=
  onDisk (() =>
    Fail.toResult (() =>
      withFile "ledger" (ledger =>
        bothWays (() =>
          let row := if Choose.either () then "this" else "that"
          Files.write (ledger, row)
          row))))
    == (["open ledger as 1", "write this to 1", "write that to 1", "close 1"], Ok ["this", "that"])

test "nested: the inner one closes first" :=
  onDisk (() =>
    Fail.toResult (() =>
      withFile "ledger" (ledger =>
        withFile "audit" (audit =>
          Files.write (audit, "seen")
          Files.write (ledger, "row")
          "done"))))
    == (["open ledger as 1", "open audit as 2", "write seen to 2", "write row to 1", "close 2", "close 1"], Ok "done")

--| A close that fails once the file is closed, as a flush might.
def flushing (file: Nat): {Fail, Files} () :=
  Files.close file
  Fail.fail "disk full closing ${file}"

test "the inner close fails: the outer one still closes, and the close's failure is the one reported" :=
  onDisk (() =>
    Fail.toResult (() =>
      withFile "ledger" (ledger =>
        closing (() => Files.open "audit") flushing (audit =>
          Files.write (ledger, "row")
          let _: () := Fail.fail "no price"
          "done"))))
    == (["open ledger as 1", "open audit as 2", "write row to 1", "close 2", "close 1"], Err "disk full closing 2")

test "the open fails: nothing to close" :=
  onDisk (() =>
    Fail.toResult (() =>
      closing (() => Fail.fail "no such file") Files.close (ledger =>
        Files.write (ledger, "row")
        "done")))
    == ([], Err "no such file")
