-- expect-error: E-TYPE-MISMATCH
-- The handler has the wrong parameter, and the list it is in says what the
-- rest of its type is: the message gives the whole type expected, not an
-- unknown "not worked out".
import Std (List, Nat, Text)

type Path (f h: Type) = { feed: f → h }

type Route (h: Type) = { handler: h }

def Route.on (path: Path f h) (handler: f): Route h := { handler = path.feed handler }

def parcel: Path (Nat → h) h := { feed = f => f 7 }

def byText (id: Text) (count: Nat): Text := id

def one: Route (Nat → Text) := Route.on parcel byText

def listed: List (Route (Nat → Text)) := [Route.on parcel byText]
