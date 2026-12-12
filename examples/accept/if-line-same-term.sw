-- An `if` line is elaborated as the nested form of its reading, so the two
-- spellings are one term: each pair below has one hash in this file's hash
-- snapshot (hash_stability). A check is `if c then e else <the lines
-- below>`; a step is `(if c then e else ()); <the lines below>`.
import Std (Empty, Fail, IO, List, Nat)

def checkLine (n: Nat): {Fail} Nat :=
  if n == 0 then Fail.fail "zero"
  let m := n + 1
  m * 2

def checkNested (n: Nat): {Fail} Nat :=
  if n == 0 then Fail.fail "zero"
  else
    let m := n + 1
    m * 2

def checkNamedLine (xs: List Nat) (i: Nat): {Fail} Nat :=
  if h: i >= xs.length then Fail.fail "off the end"
  xs.getLt i

def checkNamedNested (xs: List Nat) (i: Nat): {Fail} Nat :=
  if h: i >= xs.length then Fail.fail "off the end" else xs.getLt i

def stepLine (loud: Bool): {IO} () :=
  if loud then IO.print "HI"
  IO.print "done"

def stepNested (loud: Bool): {IO} () := (if loud then IO.print "HI" else ()); IO.print "done"

-- A branch whose type is only `Empty` is wrapped in `Empty.absurd`, as the
-- nested form must write it.
def absurdLine (n: Nat): {Fail} Nat :=
  if n == 0 then Fail.stop "zero"
  n

def absurdNested (n: Nat): {Fail} Nat := if n == 0 then Empty.absurd (Fail.stop "zero") else n

-- In a proof the line is the split.
theorem splitLine ∀ (n: Nat): n = 0 ∨ n > 0 :=
  if h: n = 0 then Inl h
  Inr arithmetic

theorem splitNested ∀ (n: Nat): n = 0 ∨ n > 0 := if h: n = 0 then Inl h else Inr arithmetic
