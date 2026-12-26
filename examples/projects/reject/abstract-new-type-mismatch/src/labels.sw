-- Abstract `new` types: outside, a value goes in and out by their functions.
namespace Labels
import Std (Nat, Text)

--| A label, made with `Label.of` and read with `text`.
abstract type Label = new Text

def Label.of (text: Text): Label := Label text

def Label.text (label: Label): Text := label.value

--| No plain way in: `parse` may refuse.
def Label.parse (text: Text): Option Label := if text == "" then None else Some (Label text)

def Label.size (label: Label): Nat := label.value.length

--| A pair of one type, with a function that has the type's parameter.
abstract type Boxed (a: Type) = new List a

def Boxed.items (boxed: Boxed a): List a := boxed.value
