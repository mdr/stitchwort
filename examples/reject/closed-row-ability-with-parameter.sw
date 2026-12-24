-- expect-error: E-ABILITY
-- A lambda for a parameter whose row is closed can't perform an ability outside
-- it, and the refusal is an error message when the row's abilities have
-- arguments that are the function's own type parameters (`db`, `r`).
import Std (IO, Throw)

ability Db (db: Type) where
  mark: Nat → {Db db} ()

def Db.transaction (body: () → {Db db, Throw r} a): {Db db, Throw r} a := body ()

def loud (id: Nat): {Db Nat, Throw Text, IO} Nat := Db.transaction (() =>
  IO.print "delivering ${id}"
  id)

def Db.keyed (key: (Nat, db)) (body: () → {Db (List db), Throw (r, Nat)} a): {Db (List db)} Nat :=
  Db.mark 0
  0

-- The row is shown as the parameter's type has it, bracketed arguments too.
def keyed (id: Nat): {Db (List Nat), IO} Nat := Db.keyed (1, 2) (() =>
  IO.print "delivering ${id}"
  id)

-- A local helper with a row of its own is refused by that row, not the
-- parameter's, so the advice is the usual one.
def helper (id: Nat): {Db Nat, Throw Text, IO} Nat := Db.transaction (() =>
  let say: Nat → {Throw Text} Nat := n =>
    IO.print "delivering ${n}"
    n
  say id)
