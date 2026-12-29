-- expect-error: E-UNKNOWN-NAME
-- A pattern names a constructor of the matched type that isn't imported: that
-- one is told, not others of the name in the library (SW-8428).
import Std (Nat, Option, Sql)

def last (pieces: Sql.Pieces a b): Nat := match pieces with
  | Last => 1
  | _ => 2

def inside (pieces: Option (Sql.Pieces a b)): Nat := match pieces with
  | Some Last => 1
  | _ => 2

type Mine = | First | Second

-- The matched type has none of the name: the library's are told, as before.
def other (mine: Mine): Nat := match mine with
  | Last => 1
  | _ => 2
