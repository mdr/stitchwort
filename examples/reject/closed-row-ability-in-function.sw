-- expect-error: E-TYPE-MISMATCH
-- A function whose row has an ability that its parameter's closed row doesn't:
-- the note names the ability and what the parameter allows, and says nothing of
-- `db` and `a`, which only the mismatch left unknown.
import Std (Clock, Fail, Instant, IO, Nat, Text, Throw)

ability Db (db: Type) where
  mark: Nat → {Db db} ()

def Db.transaction (busy: Text → {Fail} r := why => Fail.fail why) (body: () → {Db db, Fail, Throw r} a):
    {Db db, Fail, Throw r} a :=
  body ()

def stamp (): {Clock, IO, Db Nat, Fail, Throw Text} Instant :=
  Db.mark 1
  IO.print "marked"
  Clock.now ()

def named (): {Clock, IO, Db Nat, Fail, Throw Text} Instant := Db.transaction stamp

-- `busy`, left out, takes no argument that doesn't name it, so the lambda is
-- `body` and the note gives the row of `body`.
def written (): {IO, Db Nat, Fail, Throw Text} Nat := Db.transaction (() =>
  IO.print "marked"
  1)
