-- What can be done with a door.
namespace Doors
import Std (Bool, Nat)

ability Doors where
  isOpen: Nat → {Doors} Bool
  enter: Nat → {Doors} Nat

--| Goes through the door of `room` with the key numbered `key`.
def through (key room: Nat) (visit: () → {Doors} Nat): {Doors} Nat :=
  if Doors.isOpen room then Doors.enter key + visit () else 0
