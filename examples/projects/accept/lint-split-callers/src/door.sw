--| Who may come in: one function with a transaction, and one without.
namespace Door

import Rooms (Inn)
import Std (Bool, Fail, Sql, Text, Throw)

def inside (key: Text) (work: () → {Sql Inn, Fail, Throw Text} Bool): {Sql Inn, Fail, Throw Text} Bool :=
  Sql.transaction (() => if key == "" then Throw.throw "no key" else work ())

def through (key: Text) (work: () → {Sql Inn, Fail, Throw Text} Bool): {Sql Inn, Fail, Throw Text} Bool :=
  if key == "" then Throw.throw "no key" else work ()
