-- expect-warning: W-NO-EFFECT
-- A call whose function is worked out by an `if` is left as written where a value of any type will do, such as an item of a list. Where the line does nothing with it, nothing ever runs it, and the warning says which one that is (SW-9073). `main` prints nothing for those, and once for each call that `run` runs.
import Std (Bool, IO, Nat, Option)

def ignore (value: a): () := ()

def hello(): {IO} Nat :=
  IO.print "hello"
  1

def note(): {IO} Nat :=
  IO.print "note"
  2

def inArguments (quiet: Bool): {IO} () :=
  ignore [(if quiet then note else hello) ()]
  ignore (Some ((if quiet then note else hello) ()))
  ignore (1, (if quiet then note else hello) ())
  IO.print "none ran"

-- None of these warns: each call runs, or there is none to run.
def run (quiet: Bool): {IO} () :=
  ignore [hello()]
  let _ := [note()]
  let _ := [1, 2]
  let _ := [1, (if quiet then note else hello) ()]
  let _ := (if quiet then note else hello) () + 1
  let kept := [(if quiet then note else hello) ()]
  IO.print "${kept.length}"

def main(): {IO} () :=
  inArguments False
  run False
