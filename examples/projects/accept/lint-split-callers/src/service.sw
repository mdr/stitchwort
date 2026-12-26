--| The routes.
namespace Service

import Door (inside, through)
import Rooms (Inn, booked, bookedOrRefused, bookedTwice, helped, helper)
import Std (Bool, Fail, Nat, Sql, Text, Throw)
import Std.Sql.Way (Kept)

-- Not reported.

def one (key: Text) (room: Nat): {Sql Inn, Fail, Throw Text} Bool := inside key (booked room "Ada")

def two (key: Text) (room: Nat): {Sql Inn, Fail, Throw Text} Bool := inside key (() => bookedTwice room "Ada" ())

def meant (key: Text) (room: Nat): {Sql Inn, Fail, Throw Text} Bool := through key (bookedOrRefused room "Ada")

def itsOwn (key: Text) (room: Nat): {Sql Inn, Fail, Throw Text} Bool := through key (helped room "Ada")

--| Played on a model, where nobody else is.
def played (): {Fail, Throw Text} Bool := (Sql.onModel ({ bookings = [] }: Inn) (way := Kept) (booked 1 "Ada")).snd

-- Reported, once a namespace runs them: `Main` does.

def bare (key: Text) (room: Nat): {Sql Inn, Fail, Throw Text} Bool := through key (booked room "Ada")

def bareTwice (key: Text) (room: Nat): {Sql Inn, Fail, Throw Text} Bool := through key (bookedTwice room "Ada")

def bareHelper (room: Nat): {Sql Inn, Fail, Throw Text} Bool := helper room "Ada"
