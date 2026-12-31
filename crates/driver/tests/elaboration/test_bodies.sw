import Std (Fail, IO, Nat, Option, Result)

def whole (by n: Nat): {Fail} Nat :=
  Fail.fail [a := ()] "call"
  n * by + 2

def loop (n: Nat): {Partial} Nat := if n == 0 then 7 else loop (n - 1)

def loopFail (n: Nat): {Partial, Fail} Nat := if n == 0 then Fail.fail "deep" else loopFail (n - 1)

def said (n: Nat): {IO} () := IO.print "hello"

test "fails: let unused" :=
  let n := (if True then whole 3 else whole 2) 4
  True

test "fails: line" :=
  (if True then whole 3 else whole 2) 4
  True

test "fails: let of a type" :=
  let n: Nat := (if True then whole 3 else whole 2) 4
  True

test "fails: under a match" := match Some 3 with
  | Some k =>
    let n := (if True then whole k else whole 2) 4
    True
  | None => False

test "passes: let _" :=
  let _ := (if True then whole 3 else whole 2) 4
  True

test "fails: let _ then line" :=
  let _ := (if True then whole 3 else whole 2) 4
  (if True then whole 3 else whole 2) 4
  True

test "passes: handled" := Fail.toResult (() => (if True then whole 3 else whole 2) 4) == Err "call"

test "passes: a computation bound to be handled" :=
  let n := (if True then whole 3 else whole 2)
  Fail.toResult (() => n 4) == Err "call"

test "passes: what another ability makes isn't run" :=
  let _ := (if True then said else said) 4
  True

test "passes: partial" :=
  let n := (if True then loop else loop) 4
  n == 7

test "passes: partial of a type" :=
  let n: Nat := (if True then loop else loop) 4
  n == 7

test "fails: partial that fails, unused" :=
  let n := (if True then loopFail else loopFail) 4
  True

test "fails: partial that fails, of a type" :=
  let n: Nat := (if True then loopFail else loopFail) 4
  True

test "fails: first partial, then fails" :=
  let n: Nat := (if True then loop else loop) 4
  let m: Nat := (if True then whole 3 else whole 2) 4
  True
