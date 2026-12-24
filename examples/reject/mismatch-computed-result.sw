-- expect-error: E-TYPE-MISMATCH
-- The rest of the type expected is computed from a list, which the message
-- gives as written: a note says what it comes to, a parameter more.
import Std (List, Nat, Text)

--| A function of a number for each hole, then of the rest.
def Takes: List Text → Type → Type
  | [], rest => rest
  | [_, ..holes], rest => Nat → Takes holes rest

--| A function of a text for each query parameter.
def Asks: List Text → Type → Type
  | [], result => result
  | [_, ..names], result => Text → Asks names result

def queryOf (path: Text): List Text := if path == "/parcels" then ["page"] else []

def on (holes: List Text) (path: Text) (handler: Takes holes (Asks (queryOf path) Text)): Nat := holes.length

def showParcel (name: Text): Text := name

def short: Nat := on ["parcel", "event"] "/parcels" (_ => showParcel)
