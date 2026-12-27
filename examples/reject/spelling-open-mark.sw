-- expect-error: E-MARK-FIELD
-- A type of known words or another can be a column, by a `Spelling.Open`: the
-- error shows the lines to write, and only the last where the spelling is
-- there already.
import Std (Json, Option, Spelling, Sql, Text)

@[json, json.names "snake_case"]
type Status = | Pending | Succeeded | @[json.other] Other (word: Text)

type Colour = | Red | Blue | Named (name: Text)

@[json]
type Delay = | Weather | @[json.other] Unknown (word: Text)

def Delay.spelling: Spelling.Open Delay := Json.openSpelling Unknown cases

-- Written as an object, so its words are given by a function.
@[json, json.tag "state"]
type Lamp = | On | @[json.other] Broken (state: Text)

@[sql]
type Refund = { id: Text, status: Status }

@[sql]
type Payment = { id: Text, status: Option Status }

@[sql]
type Car = { id: Text, colour: Colour }

@[sql]
type Train = { id: Text, delay: Delay }

@[sql]
type Room = { id: Text, lamp: Lamp }

-- No words for a type that holds two things.
type Load = | Empty | Full (what: Text) (whose: Text)

@[sql]
type Parcel = { id: Text, load: Load }
