-- expect-error: E-TYPE-MISMATCH
-- A tuple where one number or text is expected: nobody writes those with
-- their constructors, so the message counts the values instead. For a list
-- it says how one is written, and for a type of the reader's own its
-- constructors.
import Std (List, Nat, Text)

type Colour = | Red | Mixed (red: Nat) (green: Nat)

def text: Text := ("a", "b")

def number: Nat := (1, 2, 3)

def list: List Nat := (1, 2)

def colour: Colour := (1, 2)

def pattern (t: Text): Nat := match t with | (a, b) => 1
