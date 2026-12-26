--| The program, on a model that does as a database would.
namespace Desk

import Rooms (Inn)
import Service (bare, bareHelper, bareTwice, itsOwn, meant, one, two)
import Std (Bool, Fail, IO, List, Sql, Text, Throw)
import Std.Sql.Way (Kept)

--| Stands for a real database: it can do `IO`.
def onDatabase (work: () → {Sql Inn, Fail, Throw Text, IO} a): {Fail, Throw Text, IO} a :=
  (Sql.onModel ({ bookings = [] }: Inn) (way := Kept) work).snd

def right (): {Fail, Throw Text, IO} List Bool := onDatabase (() => [one "k" 1, two "k" 2])

def rightAsMeant (): {Fail, Throw Text, IO} Bool := onDatabase (() => meant "k" 4)

def rightByItself (): {Fail, Throw Text, IO} Bool := onDatabase (() => itsOwn "k" 5)

--| Reported.
def wrong (): {Fail, Throw Text, IO} Bool := onDatabase (() => bare "k" 1)

--| Reported.
def wrongTwice (): {Fail, Throw Text, IO} Bool := onDatabase (() => bareTwice "k" 1)

--| Reported.
def wrongHelper (): {Fail, Throw Text, IO} Bool := onDatabase (() => bareHelper 1)
